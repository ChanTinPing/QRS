module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentNativeGram
@[expose] public section

/-! Absolute cost of the occupied fourth diagonal in the *effective*
wedge approximation. There is one true triple-codegree term, two
ordinary codegrees, and a degree term. It is not the signed Gram term,
nor the true occupied-diagonal covariance paid separately. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

theorem effective_adjacent_fourth_diagonal_charge {V : Type*} [Fintype V]
    (A B : V→V→ℝ) (a v c : V) (q p M D J : ℝ)
    (hA : ∀ x y,0≤A x y) (hq : 0≤q) (hp : 0≤p)
    (hB : ∀ x y,|B x y|≤2*q*(A x y+p))
    (hJ : (∑ x,A v x*A c x*A x a)≤J)
    (hda : (∑ x,A v x*A x a)≤D)
    (hdc : (∑ x,A v x*A c x)≤D)
    (hDeg : (∑ x,A v x)≤M) :
    (∑ x,A v x*|B c x*B x a|)≤4*q^2*(J+2*p*D+p^2*M) := by
  have hEx (x : V) : A v x*(2*q*(A c x+p))*(2*q*(A x a+p))=
      4*q^2*(A v x*A c x*A x a+p*(A v x*A x a)+p*(A v x*A c x)+p^2*A v x) := by ring
  calc
    _ ≤ ∑ x,A v x*(2*q*(A c x+p))*(2*q*(A x a+p)) := by
      refine Finset.sum_le_sum (fun x _=>?_ )
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hB c x) (hB x a) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hq) (add_nonneg (hA c x) hp))) (hA v x)
    _ =4*q^2*((∑ x,A v x*A c x*A x a)+p*(∑ x,A v x*A x a)+
        p*(∑ x,A v x*A c x)+p^2*(∑ x,A v x)) := by
      simp only [hEx, ←Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha := mul_le_mul_of_nonneg_left hda hp
      have hc := mul_le_mul_of_nonneg_left hdc hp
      have hv := mul_le_mul_of_nonneg_left hDeg (sq_nonneg p)
      linarith only [hJ,ha,hc,hv]

theorem native_effective_fourth_diagonal_scale
    (n p D q J : ℝ) (hp : 0≤p) (hD : 0<D) (hq : q^2*D≤1)
    (hDq : D=n*p^2) (hJ : 0≤J) :
    4*q^2*(J+2*p*(2*D)+p^2*(2*n*p))≤4*J/D+24*p := by
  have hu : q^2≤1/D := (le_div_iff₀ hD).mpr hq
  have heq : J+2*p*(2*D)+p^2*(2*n*p)=J+6*p*D := by
    rw [hDq]; ring
  rw [heq]
  calc
    _ ≤ 4*(1/D)*(J+6*p*D) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num))
        (by positivity)
    _ = _ := by
      field_simp
      ring

end
end JSP960.TrueFourCycle
