module

/-
One-request Lean 4.37.1 frontend worker. Reusing an elaborator process would
also reuse process-global initializer effects. The coordinator keeps the
transport but starts a fresh process for each module.
-/

public import Lean

open Lean Elab

namespace ReplayWorker

private unsafe def compile (mod root src dest : String) (deps : List String) : IO Bool := do
  let moduleName ← moduleNameOfFileName src (some ⟨root⟩)
  unless moduleName == mod.toName do
    throw (IO.userError s!"module name mismatch: {moduleName} vs {mod}")
  let input ← IO.FS.readFile src
  let ctx := Parser.mkInputContext input src
  let (header, _, diagnostics) ← Parser.parseHeader ctx
  unless diagnostics.toList.isEmpty do
    throw (IO.userError s!"invalid source header for {mod}")
  let explicit := HeaderSyntax.imports header (includeInit := false)
  unless (explicit.toList.map (·.module)).eraseDups == deps.map String.toName do
    throw (IO.userError s!"unexpected imports for {mod}")
  let opts := warningAsError.set {} true
  enableInitializersExecution
  let result ← runFrontend input opts src moduleName (trustLevel := 0)
    (oleanFileName? := some ⟨dest⟩)
  return result.isSome

unsafe def serve : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let line ← stdin.getLine
  let nonce :: mod :: root :: src :: dest :: deps := line.trimAsciiEnd.toString.splitOn "\t"
    | throw (IO.userError "malformed worker request")
  let ok ← try compile mod root src dest deps catch e =>
    IO.eprintln s!"{src}:1:1: error: {e}"
    pure false
  (← IO.getStderr).flush
  let status := if ok then "OK" else "FAIL"
  stdout.putStrLn s!"\nJSP960_DONE\t{nonce}\t{status}"
  stdout.flush
  return if ok then 0 else 1

end ReplayWorker

public unsafe def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do throw (IO.userError "unexpected worker arguments")
  initSearchPath (← Lean.getBuildDir)
  ReplayWorker.serve
