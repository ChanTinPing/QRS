module

/-
Lean 4.19 strict replay worker. The header is specific to the pinned private
sources (ordinary imports, no prelude). Reuse only the mapped module data
within a single coordinator invocation over immutable verified dependencies.

The traversal and initial command state follow Lean/Environment.lean and
Lean/Language/Lean.lean in 4.19 (Apache-2.0, Microsoft Corporation).
-/
public import Lean
@[expose] public section

open Lean Lean.Elab Lean.Language

namespace ReplayWorker

structure Mapped where
  data : ModuleData
  region : CompactedRegion
  hasInitializer : Bool

abbrev Cache := IO.Ref (Std.HashMap Name Mapped)

def getModule (cache : Cache) (name : Name) : IO Mapped := do
  if let some m := (← cache.get).get? name then return m
  let (data, region) ← readModuleData (← findOLean name)
  let hasInitializer := data.entries.any fun (ext, entries) =>
    !entries.isEmpty && (ext == regularInitAttr.ext.name || ext == builtinInitAttr.ext.name)
  let m := { data, region, hasInitializer : Mapped }
  cache.modify (·.insert name m)
  return m

-- Same depth-first order and duplicate elimination as Lean.importModulesCore.
-- Build an empty ImportState for every job. No prior Environment is extended.
partial def readImports (cache : Cache) (imports : Array Import) : ImportStateM Unit := do
  for i in imports do
    if i.runtimeOnly || (← get).moduleNameSet.contains i.module then continue
    modify fun s => { s with moduleNameSet := s.moduleNameSet.insert i.module }
    let m ← getModule cache i.module
    readImports cache m.data.imports
    modify fun s => { s with
      moduleData := s.moduleData.push m.data
      regions := s.regions.push m.region
      moduleNames := s.moduleNames.push i.module }

-- Initializers are process-global in 4.19. Refuse a change even in their
-- relative order, before withImporting can run any new initializers.
def initializers (cache : Cache) (s : ImportState) : IO (Array Name) := do
  let modules ← cache.get
  return s.moduleNames.filter fun n => ((modules.get? n).map (·.hasInitializer)) == some true

def profiles (cache : Cache) (roots : List String) : IO Unit := do
  for root in roots do
    let (_, s) ← ImportStateM.run (readImports cache #[{ module := root.toName }])
    IO.println (String.intercalate "\t" (root :: (← initializers cache s).toList.map toString))

partial def lastState (s : Language.Lean.CommandParsedSnapshot) : Command.State :=
  match s.nextCmdSnap? with
  | none => s.resultSnap.get.cmdState
  | some next => lastState next.get

def initialState (env : Environment) (opts : Options) (ctx : Parser.InputContext)
    (stx : Syntax) : Command.State :=
  let cmdState := Command.mkState env {} opts
  { cmdState with
    infoState := {
      enabled := true
      trees := #[InfoTree.context (.commandCtx {
        env
        fileMap := ctx.fileMap
        ngen := { namePrefix := `_import }
      }) (InfoTree.node
          (Info.ofCommandInfo { elaborator := `header, stx })
          (stx[1].getArgs.toList.map (fun importStx =>
            InfoTree.node (Info.ofCommandInfo {
              elaborator := `import
              stx := importStx
            }) #[].toPArray'
          )).toPArray'
      )].toPArray'
    }
  }

unsafe def compile (cache : Cache) (expected : Option (Array Name))
    (mod src dest : String) (deps : List String) : IO (Option (Array Name)) := do
  let moduleName ← moduleNameOfFileName src (System.FilePath.mk src).parent
  unless moduleName == mod.toName do
    throw (IO.userError s!"module name mismatch: {moduleName} vs {mod}")
  let opts := internal.cmdlineSnapshots.set (Elab.async.set (warningAsError.set {} true) true) true
  let ctx := Parser.mkInputContext (← IO.FS.readFile src) src
  let (stx, parserState, log) ← Parser.parseHeader ctx
  if ← reportMessages log opts then throw (IO.userError "header error")
  let stx := stx.unsetTrailing
  let imports := headerToImports stx
  -- The manifest records distinct explicit imports. Preserve duplicates in
  -- the actual header exactly as provided by the frontend.
  unless stx[0].isNone && !imports.any (·.runtimeOnly) &&
      (imports.toList.drop 1 |>.map (·.module) |>.eraseDups) == deps.map String.toName do
    throw (IO.userError s!"unexpected imports for {mod}")
  let (_, s) ← ImportStateM.run (readImports cache imports)
  let current ← initializers cache s
  if let some prev := expected then
    if prev != current then return none
  -- One thread, pinned toolchain, no native plugins, no region ever freed.
  -- See Lean/ImportingFlag.lean for the restrictions on this operation.
  enableInitializersExecution
  let env ← withImporting <| finalizeImport s imports opts 0 false true
  let env := env.setMainModule moduleName
  let state := initialState env (← Language.Lean.reparseOptions opts) ctx stx
  let t ← Language.Lean.processCommands ctx parserState state
  let snaps := toSnapshotTree t.get
  if ← snaps.runAndReport opts then throw (IO.userError s!"elaboration failed for {mod}")
  -- writeModule calls mkModuleData, which waits for the checked kernel environment.
  writeModule (lastState t.get).env dest
  return some current

unsafe def serve (cache : Cache) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut expected := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let nonce :: mod :: src :: dest :: deps := (line.dropRightWhile (fun c => c == '\n' || c == '\r')).splitOn "\t"
      | throw (IO.userError "malformed worker request")
    let status ← try
      expected ← compile cache expected mod src dest deps
      pure (if expected.isSome then "OK" else "RESET")
    catch e =>
      IO.eprintln s!"{src}: {e}"
      pure "FAIL"
    (← IO.getStderr).flush
    stdout.putStrLn s!"\nJSP960_DONE\t{nonce}\t{status}"
    stdout.flush
    if status != "OK" then return 1
  return 0

end ReplayWorker

unsafe def main (args : List String) : IO UInt32 := do
  let some bin := (← IO.appPath).parent | throw (IO.userError "missing toolchain bin path")
  let some root := bin.parent | throw (IO.userError "missing toolchain root")
  initSearchPath root
  let cache ← IO.mkRef (∅ : Std.HashMap Name ReplayWorker.Mapped)
  match args with
  | "profiles" :: roots => ReplayWorker.profiles cache roots; return 0
  | [] => ReplayWorker.serve cache
  | _ => throw (IO.userError "unexpected arguments")
