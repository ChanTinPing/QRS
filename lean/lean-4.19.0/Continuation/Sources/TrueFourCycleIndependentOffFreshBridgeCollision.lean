module

public import TrueFourCycleEffectiveLinkMixing
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I]

/-- Endpoint w remains fixed. The sole zero outer duration is the
prescribed terminal closure, removed before this lemma is applied. -/
theorem off_fresh_bridge_collision_bill
    (K : ℕ→I→I→ℝ) (s a d b : ℕ) (v w : I) (U V : ℝ)
    (hd : 0<d) (hOuter : 0<a+b) (hTot : 2*s≤a+d+b)
    (hU : 0≤U) (hV : 0≤V)
    (hP : ∀ t x y,0≤K t x y)
    (hShort : ∀ t>0,∀ x y,K t x y≤U)
    (hLong : ∀ t≥s,∀ x y,K t x y≤V)
    (hComp : ∑ z,K a v z*K b z w=K (a+b) v w) :
    (∑ z,K a v z*K d z z*K b z w)≤U*V := by
  by_cases hD : s≤d
  · calc
      _ ≤ ∑ z,V*(K a v z*K b z w) := by
        apply sum_le_sum
        intro z _
        rw [show K a v z*K d z z*K b z w=K d z z*(K a v z*K b z w) by ring]
        exact mul_le_mul_of_nonneg_right (hLong d hD z z) (mul_nonneg (hP _ _ _) (hP _ _ _))
      _ = V*K (a+b) v w := by rw [←mul_sum,hComp]
      _ ≤ _ := by
        rw [mul_comm U V]
        exact mul_le_mul_of_nonneg_left (hShort _ hOuter v w) hV
  · have hAB : s≤a+b := by omega
    calc
      _ ≤ ∑ z,U*(K a v z*K b z w) := by
        apply sum_le_sum
        intro z _
        rw [show K a v z*K d z z*K b z w=K d z z*(K a v z*K b z w) by ring]
        exact mul_le_mul_of_nonneg_right (hShort d hd z z) (mul_nonneg (hP _ _ _) (hP _ _ _))
      _ = U*K (a+b) v w := by rw [←mul_sum,hComp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLong _ hAB v w) hU

omit [Fintype I] in
theorem off_fresh_bridge_forbidden_label_bill
    (K : ℕ→I→I→ℝ) (s a b : ℕ) (v z w : I) (U V : ℝ)
    (ha : 0<a) (hb : 0<b) (hTot : 2*s≤a+b)
    (hU : 0≤U) (hV : 0≤V)
    (hP : ∀ t x y,0≤K t x y)
    (hShort : ∀ t>0,∀ x y,K t x y≤U)
    (hLong : ∀ t≥s,∀ x y,K t x y≤V) :
    K a v z*K b z w≤U*V := by
  by_cases hA : s≤a
  · rw [mul_comm U V]
    exact mul_le_mul (hLong _ hA v z) (hShort _ hb z w) (hP _ _ _) hV
  · exact mul_le_mul (hShort _ ha v z) (hLong _ (by omega) z w) (hP _ _ _) hU

#print axioms off_fresh_bridge_collision_bill
#print axioms off_fresh_bridge_forbidden_label_bill
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
