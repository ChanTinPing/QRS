module

public import SATNullSchurControlTrace
@[expose] public section

/-! Check a whole Schur node by composing the table, conversion and dyadic
subdivision equalities with the real-variable soundness theorem. -/

namespace Response.SATSign

def NullSchurNodeCheck (d n m : ℕ) (row : SchurNullNodeRow) (three : Bool) : Prop :=
  let tab := nullSchurChartTable row three
  tab.fits n m=true ∧ schurBernsteinTableCheck d n m (nullSchurControlTable n m tab)=true

theorem NullSchurNodeCheck.chart {d n m : ℕ} {row : SchurNullNodeRow} {three : Bool}
    (h : NullSchurNodeCheck d n m row three) (hy : row.yUnits<10^6) :
    ∀ s∈Set.Icc (0:ℝ) 1, ∀ x∈Set.Icc (0:ℝ) 1,
      nullSchurChartRead three row.q s x≤row.chartPrice s x := by
  obtain ⟨hFit,hCheck⟩ := h
  obtain ⟨hn,hm⟩ := SchurIntTable.fits_sound hFit
  exact fun _ hs _ hx => nullSchurControlTable_sound row three hn hm hCheck hy hs hx

theorem check_from_traces (d n m : ℕ) (row : SchurNullNodeRow) (three : Bool)
    (tab : SchurIntTable) (controls : List (List ℤ))
    (ht : nullSchurChartTable row three=tab) (hc : nullSchurControlTable n m tab=controls)
    (hFit : tab.fits n m=true) (hCheck : schurBernsteinTableCheck d n m controls=true) :
    NullSchurNodeCheck d n m row three := by
  dsimp only [NullSchurNodeCheck]
  rw [ht,hc]
  exact ⟨hFit,hCheck⟩

def tableNonneg (tab : List (List ℤ)) : Bool :=
  tab.all fun row => row.all fun x => decide (0 ≤ x)

private theorem getD_all {α : Type} {xs : List α} {p : α → Bool} {z : α}
    (hz : p z = true) (hx : xs.all p = true) (i : ℕ) : p (xs.getD i z) = true := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.all_eq_true.mp hx _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : xs.length ≤ i)]
    exact hz

theorem check_leaf (d n m : ℕ) (tab : List (List ℤ))
    (h : tableNonneg tab = true) : schurBernsteinTableCheck d n m tab = true := by
  have hh : rectCoeffsNonneg n m (nullRectCoeff tab) = true := by
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro j _
    have hr : (tab.getD i []).all (fun x => decide (0 ≤ x)) = true :=
      getD_all (p := fun row : List ℤ => row.all fun x => decide (0 ≤ x)) rfl h i
    exact getD_all (p := fun x : ℤ => decide (0 ≤ x)) (z := 0) rfl hr j
  cases d <;> simp [schurBernsteinTableCheck,hh]

theorem check_branch (d n m : ℕ) (tab left right : List (List ℤ))
    (hl : nullRectLeftTable n m tab=left) (hr : nullRectRightTable n m tab=right)
    (h₁ : schurBernsteinTableCheck d m n left=true) (h₂ : schurBernsteinTableCheck d m n right=true) :
    schurBernsteinTableCheck (d+1) n m tab=true := by
  rw [schurBernsteinTableCheck]
  split
  · rfl
  · rw [hl,hr,h₁,h₂]
    rfl

end Response.SATSign
end

public meta section
namespace Response.SATSign

open Lean Meta Elab Tactic

private def bernsteinTrace (d n m : ℕ) (tab : List (List ℤ)) (lit : Expr) : MetaM Expr := do
  -- The proposed result is checked by the equality required by check_leaf.
  if tab.all (fun row => row.all fun x => decide (0 ≤ x)) then
    return mkAppN (mkConst ``check_leaf) #[mkNatLit d,mkNatLit n,mkNatLit m,lit,← mkEqRefl (toExpr true)]
  else
    match d with
    | 0 => throwError "negative Bernstein controls at the last subdivision level"
    | next+1 =>
      let left := nullRectLeftTable n m tab
      let right := nullRectRightTable n m tab
      let l := toExpr left
      let r := toExpr right
      let h₁ ← bernsteinTrace next m n left l
      let h₂ ← bernsteinTrace next m n right r
      return mkAppN (mkConst ``check_branch)
        #[mkNatLit next,mkNatLit n,mkNatLit m,lit,l,r,← mkEqRefl l,← mkEqRefl r,h₁,h₂]

/-- Check the concrete node against the true chart polynomial and the finite
subdivision. Integer arithmetic is validated by each generated equality. -/
elab "schur_certificate" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← goal.getType
  let args := t.getAppArgs
  unless t.getAppFn.isConstOf ``NullSchurNodeCheck && args.size=5 do
    throwError "expected a `NullSchurNodeCheck` goal"
  let d ← unsafe evalExpr ℕ (mkConst ``Nat) args[0]!
  let n ← unsafe evalExpr ℕ (mkConst ``Nat) args[1]!
  let m ← unsafe evalExpr ℕ (mkConst ``Nat) args[2]!
  let table ← unsafe schurChartTableProof args[3]! args[4]!
  unless table.value.fits n m do
    throwError "polynomial table exceeds the certificate dimensions"
  let controls ← schurControlTableProof n m table.value table.literal
  let h ← bernsteinTrace d n m controls.value controls.literal
  let proof := mkAppN (mkConst ``check_from_traces)
    (args ++ #[table.literal,controls.literal,table.proof,controls.proof,← mkEqRefl (toExpr true),h])
  goal.assign proof
  replaceMainGoal []

end Response.SATSign
end
