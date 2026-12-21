module

public import SATReversePaidAncestors
@[expose] public section

/-! The full volume of each row: first aggregate the prices at a
fixed forward record, then average under that actual cavity law. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def remainEven (n d : ℕ) := n-d
def remainOdd (n d : ℕ) := n-(d+1)

theorem directLevel_total (n : ℕ) :
    (∑' a,∑' c,∑' k,directLevel n k a c) ≤ visibleVariableBill n (remainEven n) (remainOdd n) := by
  rw [(_root_.tsum_comm (α := ENNReal))]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro c
  unfold directLevel
  simp_rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  rw [(_root_.tsum_prod' (α := ENNReal)),(_root_.tsum_comm (α := ENNReal)),tsum_fintype]
  refine le_trans (le_of_eq ?_) (direct_visible_sum n (clauseFixedCavity n c) (interiorized clauseFieldVal))
  exact Finset.sum_congr rfl fun b _=>(_root_.tsum_comm (α := ENNReal))

theorem armLevel_total (n : ℕ) (a : VariableLabel n) :
    (∑' s,∑' t,∑' b,∑' k,armLevel n k a s t b) ≤
    averagedClauseArmSeries (variableFixedCavity n a) (interiorized variableFieldVal)
      n (remainEven n) (remainOdd n) := by
  rw [(_root_.tsum_comm (α := ENNReal))]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro t
  unfold armLevel
  simp_rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  rw [(_root_.tsum_comm (α := ENNReal)),tsum_fintype]
  refine le_trans (le_of_eq ?_) (alongside_visible_sum n (variableFixedCavity n a)
    (interiorized variableFieldVal) (finiteBareCell n t) (cutRead n))
  exact Finset.sum_congr rfl fun b _=>(_root_.tsum_comm (α := ENNReal))

theorem pairLevel_total (n : ℕ) :
    (∑' a,∑' c,∑' k,pairLevel n a c k) ≤
      visiblePairBase n + 2*visibleClauseArmBill n (remainEven n) (remainOdd n) := by
  unfold visiblePairBase visibleClauseArmBill
  rw [two_mul,← (_root_.tsum_add (α := ENNReal)),← (_root_.tsum_add (α := ENNReal))]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro a
  dsimp only
  rw [(_root_.tsum_prod' (α := ENNReal))]
  have hp (c : ClauseLabel n) : (∑' k,pairLevel n a c k) =
      pairLevel n a c 0 + ∑' k,pairLevel n a c (k+1) := tsum_eq_zero_add' (CompleteLattice.summable (α := ℝ≥0∞))
  simp_rw [hp,pairLevel,(_root_.tsum_add (α := ENNReal)),ENNReal.tsum_mul_left]
  simp only [← mul_add]
  refine mul_le_mul' (le_refl (variableCavityRecordLaw (variableLabelCell n a))) ?_
  apply add_le_add
  · rw [(_root_.tsum_comm (α := ENNReal)),tsum_fintype]
    exact le_of_eq (Finset.sum_congr rfl fun b _=>(_root_.tsum_prod' (α := ENNReal)))
  · simp only [(_root_.tsum_prod' (α := ENNReal)),(_root_.tsum_add (α := ENNReal))]
    exact add_le_add (armLevel_total n a)
      ((le_of_eq (_root_.tsum_comm (α := ENNReal))).trans (armLevel_total n a))

#print axioms directLevel_total
#print axioms armLevel_total
#print axioms pairLevel_total
end Response.SATModel.ReverseReport
