module

/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
The Apache 2.0 license in SpinGlassReplay.LICENSE applies to this file.
Original authors: Kim Morrison, Sebastian Ullrich
SPDX-License-Identifier: Apache-2.0

Adapted from Lean 4.34.1 src/lean/LeanChecker.lean (replayFromImports).
This version imports the external base once, replays the local DAG in a
single kernel environment and checks coverage, duplicates and endpoints.
Writes KernelNames.tsv in the working directory. Run on a freshly compiled
flat snapshot. LEAN_PATH must list only external dependencies. This tool
uses Lean's own kernel and trusts the external objects. The audit module
is excluded and is checked separately.
-/
public import Lean.CoreM
public import Lean.Replay
public import Lean.Data.Json
@[expose] public section

open Lean

deriving instance BEq for Lean.InductiveVal

private structure LocalUnit where
  name : Name
  deps : Array Import
  data : ModuleData

private def loadLocal (root : System.FilePath) (base : String) : IO LocalUnit := do
  let file := root / (base ++ ".olean")
  let mut paths := #[file]
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  if ← server.pathExists then
    paths := paths.push server
    if ← priv.pathExists then paths := paths.push priv
  else if ← priv.pathExists then
    throw <| IO.userError s!"missing server data: {base}"
  let parts ← readModuleDataParts paths
  let some (pub, _) := parts[0]? | throw <| IO.userError s!"missing module: {base}"
  let some (data, _) := parts.back? | throw <| IO.userError s!"missing data: {base}"
  return ⟨base.toName, pub.imports, data⟩

private def snapshot (root : System.FilePath) (expected : Nat) : IO (Array LocalUnit) := do
  let mut src := #[]
  let mut obj := #[]
  for entry in ← root.readDir do
    let some stem := entry.path.fileStem | continue
    if stem == "AuditRelease" then continue
    match entry.path.extension with
    | some "lean" => src := src.push stem
    | some "olean" => obj := obj.push stem
    | _ => pure ()
  let names := src.qsort (· < ·)
  unless names == obj.qsort (· < ·) do
    throw <| IO.userError "snapshot .lean and .olean module sets disagree"
  unless names.size == expected && names.contains "SpinGlass" do
    throw <| IO.userError s!"expected {expected} modules including SpinGlass, found {names.size}"
  let mods ← names.mapM (loadLocal root)
  let mut reach : NameSet := ({} : NameSet).insert "SpinGlass".toName
  for _ in [:mods.size] do
    for m in mods do
      if reach.contains m.name then
        for i in m.deps do reach := reach.insert i.module
  for m in mods do
    unless reach.contains m.name do
      throw <| IO.userError s!"{m.name} is outside the SpinGlass import graph"
  return mods

-- Compare the entire replayed record including theorem values.
private def agrees : ConstantInfo → ConstantInfo → Bool
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b && Expr.equal a.type b.type && Expr.equal a.value b.value
  | .inductInfo a, .inductInfo b => a == b
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

private def report (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

private structure Stats where
  owners : Std.HashMap Name Name := {}
  constantModules : NameSet := {}
  theoremModules : NameSet := {}
  theorems : Nat := 0
  repeats : Nat := 0
  deriving Inhabited

-- A generated theorem can be stored by more than one module. Require
-- identical statements and proofs before counting such a name only once.
private def replayLocal (k : Kernel.Environment) (m : LocalUnit) (stats : Stats) :
    IO (Kernel.Environment × Stats) := do
  let d := m.data
  unless d.constNames.size == d.constants.size do
    throw <| IO.userError s!"{m.name}: name and declaration counts disagree"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut st := stats
  let mut seen : NameSet := {}
  for name in d.constNames, ci in d.constants do
    unless name == ci.name do
      throw <| IO.userError s!"{m.name}: name mismatch {name}, {ci.name}"
    if seen.contains name then throw <| IO.userError s!"{m.name}: duplicate within module {name}"
    seen := seen.insert name
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"{m.name}: replay would skip unsafe/partial {name}"
    match ci with
    | .axiomInfo _ | .quotInfo _ | .opaqueInfo _ =>
      throw <| IO.userError s!"{m.name}: axiom, quotient or opaque declaration {name}"
    | _ => pure ()
    if let some old := k.find? name then
      let some owner := stats.owners[name]? |
        throw <| IO.userError s!"{m.name}: duplicate of external declaration {name}"
      let (.thmInfo t, .thmInfo u) := (ci, old) |
        throw <| IO.userError s!"{m.name}: non-theorem collision with {owner}: {name}"
      unless t.levelParams == u.levelParams && t.all == u.all && Expr.equal t.type u.type do
        throw <| IO.userError s!"{m.name}: different statement from {owner}: {name}"
      unless Expr.equal t.value u.value do
        throw <| IO.userError s!"{m.name}: different proof from {owner}: {name}"
      report s!"DUP {m.name} from {owner}: {name}, identical theorem"
      st := { st with repeats := st.repeats + 1 }
      continue
    if st.owners.contains name then throw <| IO.userError s!"declaration disappeared: {name}"
    st := { st with owners := st.owners.insert name m.name,
                     constantModules := st.constantModules.insert m.name }
    if ci.isTheorem then
      st := { st with theoremModules := st.theoremModules.insert m.name, theorems := st.theorems + 1 }
    cs := cs.insert name ci
  let k' ← k.replay cs
  for ci in d.constants do
    let some actual := k'.find? ci.name |
      throw <| IO.userError s!"{m.name}: missing after replay {ci.name}"
    unless agrees ci actual do
      throw <| IO.userError s!"{m.name}: unequal after replay {ci.name}"
  return (k', st)

-- The imported constants live in stage 1. Enumerate every entry actually
-- added by the kernel in stage 2, including generated inductive declarations.
private def checkCoverage (k : Kernel.Environment) (st : Stats) (wanted : List String) : IO Unit := do
  let actual := k.constants.foldStage2 (fun a n ci => a.push (n, ci.isTheorem))
    (#[] : Array (Name × Bool))
  unless actual.size == st.owners.size do throw <| IO.userError "unexpected kernel constant count"
  let mut names := ""
  for (name, theoremFlag) in actual do
    unless st.owners.contains name do throw <| IO.userError s!"extra kernel declaration {name}"
    let label := toString name
    if label.contains '\t' || label.contains '\r' || label.contains '\n' then
      throw <| IO.userError s!"invalid TSV name: {name}"
    names := names ++ (if theoremFlag then "T" else "C") ++ "\t" ++ label ++ "\n"
  let mut seen : NameSet := {}
  for text in wanted do
    let name := text.toName
    if seen.contains name then throw <| IO.userError s!"repeated endpoint {name}"
    seen := seen.insert name
    unless st.owners.contains name && (k.find? name).any (·.isTheorem) do
      throw <| IO.userError s!"missing local theorem {name}"
  IO.FS.writeFile "KernelNames.tsv" names

def main (args : List String) : IO Unit := do
  let dir :: count :: wanted := args |
    throw <| IO.userError "usage: SpinGlassReplay.lean SNAPSHOT MODULE_COUNT ENDPOINT ..."
  if wanted.isEmpty then throw <| IO.userError "missing endpoints"
  let some expected := count.toNat? | throw <| IO.userError "expected a module count"
  let start ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let mods ← snapshot ⟨dir⟩ expected
  let mut names : NameSet := {}
  for m in mods do
    if names.contains m.name then throw <| IO.userError s!"duplicate module {m.name}"
    names := names.insert m.name
  let mut ext := #[]
  let mut added : NameSet := {}
  for m in mods do
    for i in m.deps do
      unless names.contains i.module || added.contains i.module do
        ext := ext.push i
        added := added.insert i.module
  report s!"Loading {ext.size} external roots once for {mods.size} local modules"
  let (_, s) ← importModulesCore ext |>.run
  let env ← finalizeImport s ext {} 0 false false (isModule := true)
  for i in env.header.modules do
    if names.contains i.module then throw <| IO.userError s!"local module in external base: {i.module}"
  report s!"External base: {env.header.modules.size} modules, {(← IO.monoMsNow) - start} ms"
  let mut k := env.toKernelEnv
  let mut done : NameSet := {}
  let mut pending := mods
  let mut n := 0
  let mut total := 0
  let mut st : Stats := {}
  while !pending.isEmpty do
    let mut next := #[]
    for m in pending do
      unless m.deps.all (fun i => !names.contains i.module || done.contains i.module) do
        next := next.push m
        continue
      (k, st) ← replayLocal k m st
      done := done.insert m.name
      n := n + 1
      total := total + m.data.constants.size
      report s!"{n}/{expected} {m.name} {m.data.constants.size} entries {(← IO.monoMsNow) - start} ms"
    if next.size == pending.size then throw <| IO.userError "dependency cycle"
    pending := next
  unless n == expected do throw <| IO.userError "incomplete replay"
  unless total == st.owners.size + st.repeats do throw <| IO.userError "count mismatch"
  checkCoverage k st wanted
  report (Json.mkObj [
    ("modules", toJson n), ("records", toJson total),
    ("duplicates", toJson st.repeats),
    ("constants", toJson st.owners.size), ("constantModules", toJson st.constantModules.toArray.size),
    ("theorems", toJson st.theorems), ("theoremModules", toJson st.theoremModules.toArray.size),
    ("endpoints", toJson wanted.length)]).compress
