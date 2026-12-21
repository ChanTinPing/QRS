module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkSignedClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The two possible placements of the long block in a closed-link
return. The outside block may contain an empty left or right leg;
only its total length is used. -/
theorem off_native_root_closed_collision_pay {V : Type*} [Fintype V]
    (P : ℕ → V → V → ℝ) (s : V) (m b c K : ℕ) (h d C : ℝ)
    (hh : 0<h) (hd : 0<d) (hC : 0≤C)
    (hbc : b<c) (hcm : c≤ m) (hOuter : 0<b+(m-c)) (hLong : 2*K≤ m)
    (hNonneg : ∀ j x y,0≤P j x y)
    (hMul : (∑ y, P b s y * P (m-c) y s)=P (b+(m-c)) s s)
    (hEntry : ∀ j,0<j→j≤ m→∀ x y,P j x y≤C/h)
    (hMixed : ∀ j,K≤j→j≤ m→∀ x y,P j x y≤C/d) :
    (∑ y, P b s y * P (c-b) y y * P (m-c) y s) ≤ C^2/(d*h) := by
  have hMid : 0<c-b := by omega
  have hm₁ : c-b≤ m := by omega
  have hm₂ : b+(m-c)≤ m := by omega
  have hscalar : C/h*(C/d)=C^2/(d*h) := by
    field_simp [hh.ne', hd.ne']
    ring
  have hscalar' : C/d*(C/h)=C^2/(d*h) := by rw [mul_comm, hscalar]
  by_cases hM : K≤c-b
  · calc
      _ ≤ ∑ y, (C/d)*(P b s y*P (m-c) y s) := by
        apply Finset.sum_le_sum
        intro y _
        rw [show P b s y*P (c-b) y y*P (m-c) y s =
          P (c-b) y y*(P b s y*P (m-c) y s) by ring]
        exact mul_le_mul_of_nonneg_right (hMixed _ hM hm₁ y y)
          (mul_nonneg (hNonneg b s y) (hNonneg (m-c) y s))
      _ = (C/d)*P (b+(m-c)) s s := by rw [←Finset.mul_sum, hMul]
      _ ≤ (C/d)*(C/h) := mul_le_mul_of_nonneg_left
        (hEntry _ hOuter hm₂ s s) (div_nonneg hC hd.le)
      _ = _ := hscalar'
  · have hO : K≤b+(m-c) := by omega
    calc
      _ ≤ ∑ y, (C/h)*(P b s y*P (m-c) y s) := by
        apply Finset.sum_le_sum
        intro y _
        rw [show P b s y*P (c-b) y y*P (m-c) y s =
          P (c-b) y y*(P b s y*P (m-c) y s) by ring]
        exact mul_le_mul_of_nonneg_right (hEntry _ hMid hm₁ y y)
          (mul_nonneg (hNonneg b s y) (hNonneg (m-c) y s))
      _ = (C/h)*P (b+(m-c)) s s := by rw [←Finset.mul_sum, hMul]
      _ ≤ (C/h)*(C/d) := mul_le_mul_of_nonneg_left
        (hMixed _ hO hm₂ s s) (div_nonneg hC hh.le)
      _ = _ := hscalar

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
