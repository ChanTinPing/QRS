module

public import SATReverseActualSingleDisclosure
@[expose] public section

/-! Arbitrarily many distances, *both* values of the old bit, and arbitrary
hidden depth per address level. This price never pays expected population. -/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open Set Finset MeasureTheory
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

def variableReverseTotal : ℝ≥0∞ :=
  (∑' d,actualPairedResample_byShape d) + (∑' d,actualOddResample d)

theorem variableReverseTotal_finite : variableReverseTotal≠∞ :=
  ENNReal.add_ne_top.mpr ⟨actual_four_bare_bills_finite.1,actual_four_bare_bills_finite.2.1⟩

def variableReverseSeries (ξ : Measure A) (x : A→InteriorField)
    (k l : ℕ→ℕ) : ℝ≥0∞ :=
  ∑ b : Bool, ((∑' d,actualSingleReadBill ξ x (k d) d b)+
    (∑' d,actualJointReadBill ξ x (l d) d b))

theorem variableReverseSeries_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ) (k l : ℕ→ℕ) :
    variableReverseSeries ξ x k l ≤ reverseRefreshFactor ξ x * (2*variableReverseTotal) := by
  have h (b : Bool) :
      (∑' d,actualSingleReadBill ξ x (k d) d b)+
      (∑' d,actualJointReadBill ξ x (l d) d b) ≤ reverseRefreshFactor ξ x * variableReverseTotal := by
    unfold variableReverseTotal
    rw [mul_add,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
    exact add_le_add ((_root_.tsum_le_tsum (α := ENNReal)) fun d=>actualSingleReadBill_bound ξ hx hH h8 (k d) d b)
      ((_root_.tsum_le_tsum (α := ENNReal)) fun d=>actualJointReadBill_bound ξ hx hH h8 (l d) d b)
  unfold variableReverseSeries
  rw [Fintype.sum_bool,two_mul,mul_add]
  exact add_le_add (h true) (h false)

#print axioms variableReverseTotal_finite
#print axioms variableReverseSeries_bound
end Response.SATModel.ReverseReport
