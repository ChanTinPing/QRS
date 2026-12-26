module

public import SATSchurBitPack
public import SATNullSchurCertificate
public meta import SATSchurBitPack
@[expose] public section

/-! The evaluator proposes a width. The kernel verifies the control
matrix, packs the entries and checks the entire subdivision itself. -/
namespace Response.SATSign.SchurBits

theorem certify (d n m : ℕ) (row : SchurNullNodeRow) (three : Bool)
    (t : SchurIntTable) (c : List (List ℤ)) (w : ℕ)
    (ht : nullSchurChartTable row three = t) (hc : nullSchurControlTable n m t = c)
    (hf : t.fits n m = true) (hw : 0 < w) (hr : ready w n m c = true)
    (h : check d w n m (m+1) 1 (pack w m c) = true) :
    NullSchurNodeCheck d n m row three := by
  dsimp only [NullSchurNodeCheck]
  rw [ht,hc]
  exact ⟨hf,sound hw (row_layout n m) (ready_matches hr) h⟩

end Response.SATSign.SchurBits
end

public meta section
namespace Response.SATSign.SchurBits

open Lean Meta Elab Tactic

def width (cs : List (List ℤ)) : ℕ :=
  2 + cs.foldl (fun z row => row.foldl (fun p c => max p c.natAbs.log2) z) 0

elab "schur_packed_certificate" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← goal.getType
  let args := t.getAppArgs
  unless t.getAppFn.isConstOf ``NullSchurNodeCheck && args.size = 5 do
    throwError "expected a NullSchurNodeCheck goal"
  let n ← unsafe evalExpr ℕ (mkConst ``Nat) args[1]!
  let m ← unsafe evalExpr ℕ (mkConst ``Nat) args[2]!
  let t ← unsafe schurChartTableProof args[3]! args[4]!
  unless t.value.fits n m do throwError "chart exceeds the given dimensions"
  let c ← schurControlTableProof n m t.value t.literal
  let w := width c.value
  unless ready w n m c.value do throwError "invalid dimensions or insufficient width"
  let truth ← mkEqRefl (toExpr true)
  let pos := mkApp (mkConst ``Nat.zero_lt_succ) (mkNatLit (w-1))
  goal.assign (mkAppN (mkConst ``certify)
    (args ++ #[t.literal,c.literal,mkNatLit w,t.proof,c.proof,truth,pos,truth,truth]))
  replaceMainGoal []

end Response.SATSign.SchurBits
end
