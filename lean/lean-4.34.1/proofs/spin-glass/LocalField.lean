module

public import GaussianFloor
public import Localization
@[expose] public section

/-!
# Localizing a finite linear Gaussian tilt

This file works at a fixed field and prepares the normalized log moment
and its positive part for integration. Priors may have zero atoms.
-/

open MeasureTheory Real Covariance GaussianFloor
namespace LocalField
open FiniteField
noncomputable section
variable {U I : Type} [Fintype U] [Fintype I]

def moment (p : U → ℝ) (A : U → I → ℝ) (a : ℝ) (x : I → ℝ) : ℝ :=
  free (tilt p A 1 x) (tilt p A 1 x) (q A) a / a

def cost (p : U → ℝ) (A : U → I → ℝ) (x : I → ℝ) : ℝ :=
  pair (tilt p A 1 x) (negQ A)

theorem moment_measurable (p : U → ℝ) (A : U → I → ℝ) (a : ℝ) :
    Measurable (moment p A a) := by
  unfold moment free tilt law Covariance.norm ray
  fun_prop

theorem cost_measurable (p : U → ℝ) (A : U → I → ℝ) :
    Measurable (cost p A) :=
  pair_measurable _ _ _

omit [Fintype U] in
theorem norm_q {A : U → I → ℝ} (ha : ∀ u, ∑ i, (A u i)^2 ≤ 1) (u v : U) :
    |q A u v| ≤ 1 := by
  have h : ∑ i, |A v i * A u i| ≤ ∑ i, ((A v i)^2 + (A u i)^2)/2 := by
    apply Finset.sum_le_sum
    intro i _
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (A v i + A u i)],
                        by nlinarith [sq_nonneg (A v i - A u i)]⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  exact (Finset.abs_sum_le_sum_abs _ _).trans (h.trans (by linarith [ha u,ha v]))

theorem scaled (p : U → ℝ) (A : U → I → ℝ) (v : ℝ) (x : I → ℝ) :
    tilt p A 1 (diag (fun _ => v) x) = tilt p A v x := by
  have he (u : U) : 1 * (∑ i, diag (fun _ => v) x i * A u i) =
      v * (∑ i, x i * A u i) := by
    simp only [diag_apply, one_mul, Finset.mul_sum, mul_assoc]
  funext u
  simp only [tilt, law, ray, Covariance.norm, he]

theorem log_convex {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    (f : U → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log (Covariance.norm p f a) / a ≤ log (Covariance.norm p f b) / b := by
  have hb := ha.trans_le hab
  have hs (u : U) : a / b * (b * f u) + (1-a/b)*0 = a * f u := by
    rw [mul_zero, add_zero, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
  have h := GaussianShift.log_partition_convex hp ht (fun u => b * f u) (fun _ => 0)
    (div_nonneg ha.le hb.le) (sub_nonneg.mpr ((div_le_one hb).mpr hab)) (by ring)
  simp only [GaussianShift.partition, hs] at h
  simp only [exp_zero, mul_one, ht, log_one, mul_zero, add_zero] at h
  rw [div_le_iff₀ ha]
  calc
    _ ≤ a/b * log (Covariance.norm p f b) := h
    _ = _ := by ring

theorem moment_mono {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u ≠ 0)
    (A : U → I → ℝ) (x : I → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    moment p A a x ≤ moment p A b x := by
  unfold moment
  rw [free_eq]
  exact log_convex (base_nonneg (tilt_nonneg hp A x) (tilt_nonneg hp A x))
    (base_total (tilt_total hp ht A x) (tilt_total hp ht A x)) _ ha hab

theorem moment_bound {p : U → ℝ} {A : U → I → ℝ}
    (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u ≠ 0)
    (hA : ∀ u, ∑ i, (A u i)^2 ≤ 1) {a : ℝ} (ha : 0 < a) (x : I → ℝ) :
    |moment p A a x| ≤ 1 := by
  rw [moment, abs_div, abs_of_pos ha, div_le_one ha]
  exact free_bound (tilt_nonneg hp A x) (tilt_total hp ht A x)
    (tilt_nonneg hp A x) (tilt_total hp ht A x) (q A) (norm_q hA) ha.le

theorem cost_bound {p : U → ℝ} {A : U → I → ℝ}
    (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u ≠ 0)
    (hA : ∀ u, ∑ i, (A u i)^2 ≤ 1) (x : I → ℝ) :
    |cost p A x| ≤ 1 := by
  have hn := base_nonneg (tilt_nonneg hp A x) (tilt_nonneg hp A x)
  have h1 := base_total (tilt_total hp ht A x) (tilt_total hp ht A x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ h1.le)
  refine Finset.sum_le_sum fun z _ => ?_
  rw [abs_mul, abs_of_nonneg (hn z), negQ, abs_of_nonneg (le_max_right _ _)]
  exact mul_le_of_le_one_right (hn z) (max_le (by linarith [(abs_le.mp
    (norm_q hA z.1 z.2)).1]) zero_le_one)

/-- A finite weighted Jensen estimate for the negative part. -/
theorem soft {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    (f : U → ℝ) {R : ℝ} (hR : 0 < R) :
    mean p (fun u => max (f u) 0) ≤ max (log (Covariance.norm p f R)/R) 0 + 1/R := by
  let Z := Covariance.norm p f R
  let B := max (log Z) 0
  have hn : 0 < Z := norm_pos hp (by rw [ht]; exact one_ne_zero) f R
  have hb : 0 ≤ B := le_max_right _ _
  have hz : Z ≤ exp B := (log_le_iff_le_exp hn).mp (le_max_left _ _)
  have hpt (u : U) :
      R * max (f u) 0 ≤ B + exp (-1-B) * (1 + exp (R*f u)) := by
    have ha := add_one_le_exp (R * max (f u) 0 + (-1-B))
    rw [Real.exp_add] at ha
    have hm : exp (R * max (f u) 0) ≤ 1 + exp (R*f u) := by
      rcases le_total (f u) 0 with h | h
      · rw [max_eq_right h, mul_zero, Real.exp_zero]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [max_eq_left h]
        exact le_add_of_nonneg_left zero_le_one
    have hm' := mul_le_mul_of_nonneg_right hm (exp_pos (-1-B)).le
    linarith
  have hsmall : exp (-1-B) * (1 + Z) ≤ 1 := by
    calc
      _ ≤ exp (-1-B) * (exp B + exp B) := mul_le_mul_of_nonneg_left
        (add_le_add (Real.one_le_exp hb) hz) (exp_pos _).le
      _ = 2 / exp 1 := by rw [mul_add, ← exp_add, sub_add_cancel, Real.exp_neg]; ring
      _ ≤ 1 := (div_le_iff₀ (exp_pos _)).mpr (by linarith [add_one_le_exp (1 : ℝ)])
  rw [← mul_le_mul_iff_right₀ hR, mul_add, mul_div_cancel₀ _ hR.ne',
      mul_max_of_nonneg _ _ hR.le, mul_div_cancel₀ _ hR.ne', mul_zero]
  calc
    _ ≤ ∑ u, (p u * B + exp (-1-B) * (p u + ray p f R u)) := by
      unfold mean
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      unfold ray
      convert mul_le_mul_of_nonneg_left (hpt u) (hp u) using 1 <;> ring
    _ = B + exp (-1-B)*(1+Z) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib, ht, one_mul]
      rfl
    _ ≤ _ := add_le_add le_rfl hsmall

theorem cost_soft {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u ≠ 0)
    (A : U → I → ℝ) {R : ℝ} (hR : 0 < R) (x : I → ℝ) :
    cost p A x ≤ max (moment p A R x) 0 + 1/R := by
  rw [moment, free_eq]
  exact soft (base_nonneg (tilt_nonneg hp A x) (tilt_nonneg hp A x))
    (base_total (tilt_total hp ht A x) (tilt_total hp ht A x))
    (fun z => -q A z.1 z.2) hR

end
end LocalField
