module

public import TrueFourCycleIndependentOffFreshBridgeCollision
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

/-- Normalized adjacency powers (not necessarily stochastic) compose.
After a fixed pointwise mixed power, preserve the endpoint coefficient
using the actual row sums. -/
theorem off_fresh_frozen_link_long_propagation
    (K : ℕ→I→I→ℝ) (t s : ℕ) (v w : I) (L U A B : ℝ)
    (hL : 0≤L) (hU : 0≤U) (hK : ∀ j x y,0≤K j x y)
    (hRow : A≤∑ z,K t v z) (hRow' : (∑ z,K t v z)≤B)
    (hShort : ∀ z,L≤K s z w) (hShort' : ∀ z,K s z w≤U)
    (hComp : ∑ z,K t v z*K s z w=K (t+s) v w) :
    L*A≤K (t+s) v w ∧ K (t+s) v w≤U*B := by
  rw [←hComp]
  constructor
  · calc
      L*A ≤ L*(∑ z,K t v z) := mul_le_mul_of_nonneg_left hRow hL
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum (fun z _=>by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (hShort z) (hK _ _ _))
  · calc
      _ ≤ ∑ z,U*K t v z := by
        apply sum_le_sum
        intro z _
        rw [mul_comm U]
        exact mul_le_mul_of_nonneg_left (hShort' z) (hK _ _ _)
      _ = U*(∑ z,K t v z) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hRow' hU

/-- Control finite long link powers directly from one-step row
degree ratios. Unlike a stochastic reversible normalization, these
powers directly count walks after division by h^k. -/
theorem off_fresh_frozen_link_row_power
    (K : ℕ→I→I→ℝ) (lo hi : ℝ) (hlo : 0≤lo) (hhi : 0≤hi)
    (hK : ∀ j x y,0≤K j x y)
    (h0 : ∀ x,∑ y,K 0 x y=1)
    (h1 : ∀ x,lo≤∑ y,K 1 x y) (h1' : ∀ x,(∑ y,K 1 x y)≤hi)
    (hComp : ∀ t x y,∑ z,K t x z*K 1 z y=K (t+1) x y) :
    ∀ t x,lo^t≤(∑ y,K t x y) ∧ (∑ y,K t x y)≤hi^t := by
  intro t
  induction t with
  | zero => intro x; simp [h0]
  | succ t ih =>
    intro x
    have hS : (∑ y,K (t+1) x y)=∑ z,K t x z*(∑ y,K 1 z y) := by
      calc
        _ = ∑ y,∑ z,K t x z*K 1 z y := sum_congr rfl (fun y _=>(hComp t x y).symm)
        _ = ∑ z,∑ y,K t x z*K 1 z y := sum_comm
        _ = _ := by simp only [mul_sum]
    obtain ⟨hT,hT'⟩ := ih x
    rw [hS,pow_succ,pow_succ]
    constructor
    · calc
        _ ≤ (∑ z,K t x z)*lo := mul_le_mul_of_nonneg_right hT hlo
        _ ≤ _ := by
          rw [sum_mul]
          exact sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (h1 z) (hK _ _ _))
    · calc
        _ ≤ ∑ z,K t x z*hi := sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (h1' z) (hK _ _ _))
        _ = (∑ z,K t x z)*hi := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hT' hhi

#print axioms off_fresh_frozen_link_long_propagation
#print axioms off_fresh_frozen_link_row_power
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
