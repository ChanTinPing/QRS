module

/-
Independent kernel replay of the JSP960 project objects on Lean 4.19.
The duplicate theorem rule follows Lean.Environment.finalizeImport
(Lean/Environment.lean, Apache-2.0, Microsoft Corporation).
-/
public import Lean
@[expose] public section

open Lean

namespace JSP960KernelReplay

structure Object where
  moduleName : String
  path : String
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

def checkObject (modules : NameSet) (env : Environment) (entry : Object) :
    IO (Environment × Counts) := do
  let name := entry.moduleName.toName
  if modules.contains name then throw (IO.userError s!"Duplicate module {name}")
  let (data, _) ← readModuleData entry.path
  -- Serialized expressions in the checked environment refer into these compacted
  -- regions. Keep them mapped until process exit.
  let imports := data.imports.toList.map (·.module)
  unless imports.head? == some `Init &&
      (imports.drop 1).eraseDups == entry.imports.toList.map String.toName do
    throw (IO.userError s!"Object imports differ from the verified source for {name}")
  for imp in data.imports do
    unless !imp.runtimeOnly && modules.contains imp.module do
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
    if let some previous := env.toKernelEnv.find? ci.name then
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
  -- Keep the first signature as the importer does. Check each later proof in
  -- its own throwaway extension of the newly checked environment.
  for proof in equivalentProofs do
    let temporaryName := Name.str name ("_kernelReplayDuplicate." ++ toString proof.name)
    let decl := Declaration.thmDecl { proof with name := temporaryName, all := [temporaryName] }
    if let .error err := env.toKernelEnv.addDeclCore 0 decl (cancelTk? := none) then
      let detail ← (err.toMessageData {}).toString
      throw (IO.userError s!"Kernel rejected duplicate proof {proof.name} in {name}. {detail}")
  return (env, {
    safe := constants.size - skipped + equivalentProofs.size
    skipped
    duplicates := equivalentProofs.size
  })

def run (plan : Plan) : IO Unit := do
  let started ← IO.monoMsNow
  let publicImports : Array Import := plan.publicImports.map fun name => { module := name.toName }
  let mut env ← importModules publicImports {} (trustLevel := 0) (loadExts := false)
  let mut modules : NameSet := ∅
  for name in env.allImportedModuleNames do
    modules := modules.insert name
  writeLine s!"Loaded {modules.size} public baseline modules."
  let mut safe := 0
  let mut skipped := 0
  let mut duplicates := 0
  let mut processed := 0
  for entry in plan.localObjects do
    let (next, counts) ← checkObject modules env entry
    -- Keep the checked kernel environment across modules. The elaborator's
    -- per-module name index cannot contain equal user names from different
    -- modules' private declaration namespaces.
    env := Environment.ofKernelEnv next.toKernelEnv
    modules := modules.insert entry.moduleName.toName
    processed := processed + 1
    safe := safe + counts.safe
    skipped := skipped + counts.skipped
    duplicates := duplicates + counts.duplicates
    if processed % 250 == 0 then
      writeLine s!"Kernel replayed {processed}/{plan.localObjects.size} modules."
  writeLine s!"TOTAL\t{processed}\t{safe}\t{skipped}\t{duplicates}\t{(← IO.monoMsNow) - started}"

end JSP960KernelReplay

def main (args : List String) : IO Unit := do
  match args with
  | [plan] => JSP960KernelReplay.run (← JSP960KernelReplay.readPlan plan)
  | _ => throw (IO.userError "Provide one kernel replay plan path.")
