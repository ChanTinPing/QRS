module

/-
Independent kernel replay of the JSP960 project objects on Lean 4.37.1.
The duplicate theorem rule follows Lean.Environment.finalizeImport
(Lean/Environment.lean, Apache-2.0, Microsoft Corporation).
-/
public import Lean

open Lean Elab

namespace JSP960KernelReplay

structure Object where
  moduleName : String
  path : String
  sourcePath : String
  imports : Array String
  deriving FromJson

structure Plan where
  publicImports : Array String
  localObjects : Array Object
  deriving FromJson

def readPlan (path : System.FilePath) : IO Plan := do
  match (Json.parse (← IO.FS.readFile path) >>= fromJson?) with
  | .ok plan => return plan
  | .error error => throw (IO.userError s!"Invalid kernel replay plan. {error}")

def writeLine (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

structure Counts where
  safe : Nat := 0
  skipped : Nat := 0
  duplicates : Nat := 0

def checkObject (modules : NameSet) (env : Kernel.Environment) (entry : Object) :
    IO (Kernel.Environment × Counts × Array CompactedRegion) := do
  let name := entry.moduleName.toName
  if modules.contains name then throw (IO.userError s!"Duplicate module {name}")
  let ctx := Parser.mkInputContext (← IO.FS.readFile entry.sourcePath) entry.sourcePath
  let (header, _, diagnostics) ← Parser.parseHeader ctx
  unless diagnostics.toList.isEmpty do
    throw (IO.userError s!"Invalid source header for {name}")
  let explicit := HeaderSyntax.imports header (includeInit := false)
  let expected := HeaderSyntax.toModuleHeader header
  unless (explicit.toList.map (·.module)).eraseDups == entry.imports.toList.map String.toName do
    throw (IO.userError s!"Source imports differ from the plan for {name}")
  let path := System.FilePath.mk entry.path
  let server := OLeanLevel.server.adjustFileName path
  let priv := OLeanLevel.private.adjustFileName path
  let paths := if expected.isModule then #[path, server, priv] else #[path]
  let parts ← readModuleDataParts paths
  let some (first, _) := parts[0]? | throw (IO.userError s!"No object data for {name}")
  let some (data, _) := parts.back? | throw (IO.userError s!"No replay data for {name}")
  unless first.isModule == expected.isModule && data.isModule == expected.isModule &&
      first.imports == expected.imports && data.imports == expected.imports do
    throw (IO.userError s!"Object imports differ from the verified source for {name}")
  for imp in data.imports do
    unless modules.contains imp.module do
      throw (IO.userError s!"Missing kernel replay dependency {imp.module} of {name}")
  unless data.constNames == data.constants.map (·.name) do
    throw (IO.userError s!"Inconsistent constant table of {name}")
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut equivalentProofs : Array TheoremVal := #[]
  let mut names : NameSet := ∅
  let mut skipped := 0
  for ci in data.constants do
    if names.contains ci.name then
      throw (IO.userError s!"Duplicate declaration {ci.name} in {name}")
    names := names.insert ci.name
    -- Lean may materialize the same equation theorem in separate modules.
    if let some previous := env.find? ci.name then
      let (.thmInfo a, .thmInfo b) := (previous, ci)
        | throw (IO.userError s!"Conflicting declaration {ci.name} in {name}")
      unless a.name == b.name && a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
        throw (IO.userError s!"Conflicting theorem signature for {ci.name} in {name}")
      equivalentProofs := equivalentProofs.push b
    else
      constants := constants.insert ci.name ci
      if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
  let env ← try env.replay constants catch err =>
    throw (IO.userError s!"Kernel rejected {name}. {err}")
  for (_, ci) in constants.toList do
    unless ci.isUnsafe || ci.isPartial || (env.find? ci.name).isSome do
      throw (IO.userError s!"Kernel omitted {ci.name} in {name}")
  -- Keep the first signature as the importer does. Check each later proof in
  -- its own throwaway extension of the newly checked environment.
  for proof in equivalentProofs do
    let temporaryName := Name.str name ("_kernelReplayDuplicate." ++ toString proof.name)
    let decl := Declaration.thmDecl { proof with name := temporaryName, all := [temporaryName] }
    if let .error err := env.addDeclCore 0 0 decl (cancelTk? := none) then
      let detail ← (err.toMessageData {}).toString
      throw (IO.userError s!"Kernel rejected duplicate proof {proof.name} in {name}. {detail}")
  return (env, {
    safe := constants.size - skipped + equivalentProofs.size
    skipped
    duplicates := equivalentProofs.size
  }, parts.map (·.2))

def run (plan : Plan) : IO Unit := do
  let started ← IO.monoMsNow
  let publicImports : Array Import := plan.publicImports.map fun name => { module := name.toName }
  let baseline ← importModules publicImports {} (trustLevel := 0) (loadExts := false)
  let mut env := baseline.toKernelEnv
  let mut modules : NameSet := ∅
  for name in baseline.allImportedModuleNames do
    modules := modules.insert name
  writeLine s!"Loaded {modules.size} public baseline modules."
  let mut safe := 0
  let mut skipped := 0
  let mut duplicates := 0
  let mut processed := 0
  -- Replayed expressions may refer to shared data in any of the mapped parts.
  -- Hold the regions for the lifetime of this kernel environment.
  let mut regions : Array CompactedRegion := #[]
  for entry in plan.localObjects do
    let (next, counts, parts) ← checkObject modules env entry
    env := next
    regions := regions ++ parts
    modules := modules.insert entry.moduleName.toName
    processed := processed + 1
    safe := safe + counts.safe
    skipped := skipped + counts.skipped
    duplicates := duplicates + counts.duplicates
    if processed % 250 == 0 then
      writeLine s!"Kernel replayed {processed}/{plan.localObjects.size} modules."
  writeLine s!"TOTAL\t{processed}\t{safe}\t{skipped}\t{duplicates}\t{(← IO.monoMsNow) - started}"
  Runtime.forget regions

end JSP960KernelReplay

public def main (args : List String) : IO Unit := do
  initSearchPath (← Lean.getBuildDir)
  match args with
  | [plan] => JSP960KernelReplay.run (← JSP960KernelReplay.readPlan plan)
  | _ => throw (IO.userError "Provide one kernel replay plan path.")
