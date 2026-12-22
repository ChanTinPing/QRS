module

public import TrueFourCycleIndependentOffFreshRegularLogFromRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Group at the actual visited rows before applying a relative log
budget. Per-candidate absolute errors would carry an unnecessary
row-width factor. Here the model is Q(s) times Q(u)^2 for each
selected positive occurrence, proved by exact visited-word counting. -/
theorem off_fresh_regular_rows_relative
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (Q : ℝ→ℝ)
    (F : DegreeGateWord→Offer→ℝ) (δ : DegreeGateWord→ℝ) :
    let U := degreeGateDirectRoster T d e p
    let O := degreeGateMixedOff U e m n
    let V := degreeGateVisitWords U e m n
    let P := degreeGatePositiveSelected U m n
    let M := Q s * ∏ a∈P,(Q (C a))^2
    let R W := ∏ t∈degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W) \ degreeGateVisitSelected T e p m n W,F W t
    (∀ W∈V, 0< Q (degreeGateIncoming C s W)) →
    (∀ W∈V,0≤δ W ∧ δ W≤1/2) →
    (∀ W∈V, |R W-Q (degreeGateIncoming C s W)|≤δ W*Q (degreeGateIncoming C s W)) →
    |(∏ a∈O,F a.1 a.2)-M|≤(Real.exp (2*∑ W∈V,δ W)-1)*M := by
  intro U O V P M R hQ hδ hR
  have ex (W : DegreeGateWord) (hW : W∈V) := off_fresh_relative_to_regular_log
    (R W) (Q (degreeGateIncoming C s W)) (δ W) (hQ W hW) (hδ W hW).1 (hδ W hW).2 (hR W hW)
  let l W := if hW : W∈V then Classical.choose (ex W hW) else 0
  have hl (W) (hW : W∈V) :
      R W=Q (degreeGateIncoming C s W)*Real.exp (l W) ∧ |l W|≤2*δ W := by
    simpa only [l,dite_eq_left hW] using (Classical.choose_spec (ex W hW))
  have hCap : ∑ W∈V,|l W|≤2*∑ W∈V,δ W := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun W hW=>(hl W hW).2)
  have hB : 0≤2*∑ W∈V,δ W :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun W hW=>(hδ W hW).1))
  have h := off_fresh_regular_factor_log_budget V R (fun W=>Q (degreeGateIncoming C s W)) l
    _ hB (fun W hW=>(hQ W hW).le) (fun W hW=>(hl W hW).1) hCap
  rw [degree_gate_visit_clock_weight T d e p m n C s Q] at h
  rw [degree_gate_mixed_off_weight_fibres T d e p m n hm hn F]
  exact h

#print axioms off_fresh_regular_rows_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
