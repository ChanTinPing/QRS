module

public import SATReverseActualJointDisclosure
public import SATReverseClauseRoot
@[expose] public section

/-! Sum over *all* original bare labels and paths. Hidden depth k
can vary with position in the series: the dominator never uses k.
This applies to variable reverse roots, odd distances, and a fixed
forward cavity and fixed reverse bit (not the whole report tree). -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Finset MeasureTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

def actualJointReadPrice (k d : ℕ) : ℝ≥0∞ :=
  ∑' s : BareShape (d+1),∑ a : OddLeafAddress d s,
     jointOldPrice k (d+1) s (oddLeafPair d s (a,false)) (oddLeafPair d s (a,true))

def actualJointReadBill (ξ : Measure A) (x : A→InteriorField) (k d : ℕ) (b : Bool) : ℝ≥0∞ :=
  ∑' s : BareShape (d+1),∑ a : OddLeafAddress d s,
     jointOldBill ξ x k (d+1) s (oddLeafPair d s (a,false)) (oddLeafPair d s (a,true)) b

theorem actualJointReadPrice_eq (k d : ℕ) :
    actualJointReadPrice k d=actualOddResample d := by
  unfold actualJointReadPrice actualOddResample
  apply congrArg tsum
  funext s
  simp_rw [joint_refresh_paid_to_scalar]
  rw [← Finset.mul_sum]
  rfl

theorem actualJointReadBill_bound (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ) (k d : ℕ) (b : Bool) :
    actualJointReadBill ξ x k d b ≤ reverseRefreshFactor ξ x * actualOddResample d := by
  rw [← actualJointReadPrice_eq k d]
  unfold actualJointReadBill actualJointReadPrice
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) fun s=>?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _=>jointOldBill_bound ξ hx hH h8 k (d+1) s _ _ ?_ b
  exact (oddLeafPair d s).injective.ne (by simp)

theorem actualJointReadBill_finite (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (h8 : Integrable (fun a=>(fieldInverse (x a))^8) ξ) (k : ℕ→ℕ) (b : Bool) :
    (∑' d,actualJointReadBill ξ x (k d) d b)≠∞ := by
  have h := (_root_.tsum_le_tsum (α := ENNReal)) fun d=>actualJointReadBill_bound ξ hx hH h8 (k d) d b
  rw [ENNReal.tsum_mul_left] at h
  exact ne_of_lt (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    actual_four_bare_bills_finite.2.1.lt_top))

#print axioms actualJointReadPrice_eq
#print axioms actualJointReadBill_bound
#print axioms actualJointReadBill_finite
end Response.SATModel.ReverseReport
