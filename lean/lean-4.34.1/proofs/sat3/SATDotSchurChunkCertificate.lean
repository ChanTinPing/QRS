module

public import SATSchurBitTrace
public import SATDotSchurChunkTrace
public meta import SATDotSchurChunkTrace
@[expose] public section

/-! The same bit-packed node certificate; chart arithmetic equalities are
checked as separate kernel declarations instead of one reduction graph. -/
namespace Response.SATSign.SchurBits.DotChunk

theorem certify (d n m : ℕ) (row : SchurNullNodeRow) (three : Bool)
    (t : SchurIntTable) (c : List (List ℤ)) (w x : ℕ)
    (ht : nullSchurChartTable row three = t) (hc : nullSchurControlTable n m t = c)
    (hf : t.fits n m = true) (hw : 0 < w) (hr : ready w n m c = true)
    (hp : pack w m c = x) (h : check d w n m (m+1) 1 x = true) :
    NullSchurNodeCheck d n m row three := by
  dsimp only [NullSchurNodeCheck]
  rw [ht,hc]
  subst x
  exact ⟨hf,sound hw (row_layout n m) (ready_matches hr) h⟩

end Response.SATSign.SchurBits.DotChunk
end

public meta section
namespace Response.SATSign.SchurBits.DotChunk

open Lean Meta Elab Tactic

elab "dot_schur_chunk_certificate" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← goal.getType
  let args := t.getAppArgs
  unless t.getAppFn.isConstOf ``NullSchurNodeCheck && args.size = 5 do
    throwError "expected a NullSchurNodeCheck goal"
  let d ← unsafe evalExpr ℕ (mkConst ``Nat) args[0]!
  let n ← unsafe evalExpr ℕ (mkConst ``Nat) args[1]!
  let m ← unsafe evalExpr ℕ (mkConst ``Nat) args[2]!
  let t ← unsafe Response.SATSign.DotChunk.schurChartTableProof args[3]! args[4]!
  unless t.value.fits n m do throwError "chart exceeds the given dimensions"
  let c ← schurControlTableProof n m t.value t.literal
  let w := width c.value
  unless ready w n m c.value do throwError "invalid dimensions or insufficient width"
  let x := pack w m c.value
  let h ← traceCheck d w n m (m+1) 1 x
  let p ← mkAuxTheorem (← mkEq (mkApp3 (mkConst ``pack) (mkNatLit w) (mkNatLit m) c.literal)
      (mkNatLit x)) (← mkEqRefl (mkNatLit x))
  let truth ← mkEqRefl (toExpr true)
  let pos := mkApp (mkConst ``Nat.zero_lt_succ) (mkNatLit (w-1))
  goal.assign (mkAppN (mkConst ``certify)
    (args ++ #[t.literal,c.literal,mkNatLit w,mkNatLit x,t.proof,c.proof,truth,pos,truth,p,h]))
  replaceMainGoal []

end Response.SATSign.SchurBits.DotChunk
end
