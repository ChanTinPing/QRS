module

public import TrueFourCycleIndependentOffFreshOriginalTapeMasks
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I]

/-- Endpoint w remains fixed. The sole zero outer duration is the
prescribed terminal closure, removed before this lemma is applied. -/
theorem off_fresh_bridge_collision_bill_finite
    (K : ℕ→I→I→ℝ) (s a d b R : ℕ) (v w : I) (U V : ℝ)
    (hd : 0<d) (hOuter : 0<a+b) (hTot : 2*s≤a+d+b) (hMax : a+d+b≤R)
    (hU : 0≤U) (hV : 0≤V)
    (hP : ∀ t x y,0≤K t x y)
    (hShort : ∀ t,0<t→t≤R→∀ x y,K t x y≤U)
    (hLong : ∀ t,s≤t→t≤R→∀ x y,K t x y≤V)
    (hComp : ∑ z,K a v z*K b z w=K (a+b) v w) :
    (∑ z,K a v z*K d z z*K b z w)≤U*V := by
  by_cases hD : s≤d
  · calc
      _ ≤ ∑ z,V*(K a v z*K b z w) := by
        apply sum_le_sum
        intro z _
        rw [show K a v z*K d z z*K b z w=K d z z*(K a v z*K b z w) by ring]
        exact mul_le_mul_of_nonneg_right (hLong d hD (by omega) z z) (mul_nonneg (hP _ _ _) (hP _ _ _))
      _ = V*K (a+b) v w := by rw [←mul_sum,hComp]
      _ ≤ _ := by
        rw [mul_comm U V]
        exact mul_le_mul_of_nonneg_left (hShort _ hOuter (by omega) v w) hV
  · have hAB : s≤a+b := by omega
    calc
      _ ≤ ∑ z,U*(K a v z*K b z w) := by
        apply sum_le_sum
        intro z _
        rw [show K a v z*K d z z*K b z w=K d z z*(K a v z*K b z w) by ring]
        exact mul_le_mul_of_nonneg_right (hShort d hd (by omega) z z) (mul_nonneg (hP _ _ _) (hP _ _ _))
      _ = U*K (a+b) v w := by rw [←mul_sum,hComp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLong _ hAB (by omega) v w) hU

omit [Fintype I] in
theorem off_fresh_bridge_forbidden_label_bill_finite
    (K : ℕ→I→I→ℝ) (s a b R : ℕ) (v z w : I) (U V : ℝ)
    (ha : 0<a) (hb : 0<b) (hTot : 2*s≤a+b) (hMax : a+b≤R)
    (hU : 0≤U) (hV : 0≤V)
    (hP : ∀ t x y,0≤K t x y)
    (hShort : ∀ t,0<t→t≤R→∀ x y,K t x y≤U)
    (hLong : ∀ t,s≤t→t≤R→∀ x y,K t x y≤V) :
    K a v z*K b z w≤U*V := by
  by_cases hA : s≤a
  · rw [mul_comm U V]
    exact mul_le_mul (hLong _ hA (by omega) v z) (hShort _ hb (by omega) z w) (hP _ _ _) hV
  · exact mul_le_mul (hShort _ ha (by omega) v z) (hLong _ (by omega) (by omega) z w) (hP _ _ _) hU

#print axioms off_fresh_bridge_collision_bill_finite
#print axioms off_fresh_bridge_forbidden_label_bill_finite
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
