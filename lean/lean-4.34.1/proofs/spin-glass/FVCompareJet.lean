module

public import FiniteField
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section

/-!
# A dimension-free second order comparison of coupled fields

Differentiating a Gibbs mean once produces a new Gibbs mean on two
copies. Three iterations give the uniform third derivative bound.
The Taylor polynomial is shared by the two arguments. Bounding the
difference of the remainders, rather than the two remainders separately,
requires only a second moment of the original field.
-/

namespace FVCompare
open Real FiniteField Covariance
noncomputable section

variable {U : Type} [Fintype U]

def addScore (g : U → ℝ) (z : U × U) := g z.1 + g z.2

theorem duplicate (p g : U → ℝ) (t : ℝ) :
    base (law p g t) (law p g t) = law (base p p) (addScore g) t := by
  have he (z : U × U) : ray (base p p) (addScore g) t z =
      ray p g t z.1 * ray p g t z.2 := by
    rw [ray, base, addScore, mul_add, exp_add, ray, ray]
    ring
  have hz : Covariance.norm (base p p) (addScore g) t =
      Covariance.norm p g t * Covariance.norm p g t := by
    unfold Covariance.norm
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; simp only [he]
  funext z
  rw [base, law, law, law, he, hz, div_mul_div_comm]

def GibbsMean (F : ℝ → ℝ) (K M : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (p g f : S → ℝ),
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x ≠ 0) ∧ (∀ x, |g x| ≤ K) ∧ (∀ x, |f x| ≤ M) ∧
    F = fun t => mean (law p g t) f

theorem mean_bound {F : ℝ → ℝ} {K M : ℝ} (h : GibbsMean F K M) (t : ℝ) :
    |F t| ≤ M := by
  obtain ⟨S, inst, p, g, f, hp, hn, _, hf, rfl⟩ := h
  have hw (x : S) : 0 ≤ law p g t x :=
    div_nonneg (mul_nonneg (hp x) (exp_pos _).le) (norm_pos hp hn g t).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, law p g t x * M := Finset.sum_le_sum fun x _ => by
      rw [abs_mul, abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_left (hf x) (hw x)
    _ = M := by rw [← Finset.sum_mul, law_total hp hn g t, one_mul]

theorem derivative_mean {F : ℝ → ℝ} {K M : ℝ} (h : GibbsMean F K M) :
    ∃ G : ℝ → ℝ, (∀ t, HasDerivAt F (G t) t) ∧ GibbsMean G (2*K) (M*(2*K)) := by
  obtain ⟨S, inst, p, g, f, hp, hn, hg, hf, rfl⟩ := h
  refine ⟨fun t => cov (law p g t) f g, mean_diff hp hn f g, S × S, inferInstance,
    base p p, addScore g, fun z => f z.1 * (g z.1 - g z.2), base_nonneg hp hp, ?_, ?_, ?_, ?_⟩
  · unfold base
    rw [Fintype.sum_prod_type]
    simpa only [← Finset.mul_sum, ← Finset.sum_mul] using mul_ne_zero hn hn
  · intro z
    exact (abs_add_le _ _).trans (by linarith [hg z.1, hg z.2])
  · intro z
    rw [abs_mul]
    exact mul_le_mul (hf _) ((abs_sub _ _).trans (by linarith [hg z.1, hg z.2]))
      (abs_nonneg _) ((abs_nonneg _).trans (hf z.1))
  · funext t
    let w := law p g t
    rw [← duplicate]
    change cov w f g = mean (base w w) _
    rw [cov, ← rep_left (show ∑ i, w i = 1 from law_total hp hn g t)
      (fun i => f i * g i), ← rep_mul w f g]
    unfold rep mean base
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

def Smooth (F : ℝ → ℝ) : Prop :=
  ∃ G H J : ℝ → ℝ, (∀ t, HasDerivAt F (G t) t) ∧ (∀ t, HasDerivAt G (H t) t) ∧
    (∀ t, HasDerivAt H (J t) t) ∧ ∀ t, |J t| ≤ 512

theorem smooth {p g : U → ℝ} {f : U × U → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    (hg : ∀ x, |g x| ≤ 1) (hf : ∀ z, |f z| ≤ 1) :
    Smooth (fun t => pair (law p g t) f) := by
  have h : GibbsMean (fun t => pair (law p g t) f) 2 1 := by
    refine ⟨U × U, inferInstance, base p p, addScore g, f, base_nonneg hp hp, ?_, ?_, hf, ?_⟩
    · unfold base
      rw [Fintype.sum_prod_type]
      simpa only [← Finset.mul_sum, ← Finset.sum_mul] using mul_ne_zero hn hn
    · intro z
      exact (abs_add_le _ _).trans (by linarith [hg z.1, hg z.2])
    · funext t
      rw [pair, duplicate]
  obtain ⟨G, hG, hg'⟩ := derivative_mean h
  obtain ⟨H, hH, hh'⟩ := derivative_mean hg'
  obtain ⟨J, hJ, hj'⟩ := derivative_mean hh'
  exact ⟨G, H, J, hG, hH, hJ, fun t => by have h := mean_bound hj' t; norm_num at h; exact h⟩

private theorem lip {F G : ℝ → ℝ} {M B x y : ℝ}
    (h : ∀ t, HasDerivAt F (G t) t) (hb : ∀ t, |t| ≤ B → |G t| ≤ M)
    (hx : |x| ≤ B) (hy : |y| ≤ B) : |F y - F x| ≤ M * |y-x| := by
  have hs : Convex ℝ (Set.Icc (-B) B) := convex_Icc _ _
  simp only [← Real.norm_eq_abs]
  exact hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t (abs_le.mpr ht))
    (abs_le.mp hx) (abs_le.mp hy)

private theorem residual {F G H J : ℝ → ℝ}
    (h₁ : ∀ t, HasDerivAt F (G t) t) (h₂ : ∀ t, HasDerivAt G (H t) t)
    (h₃ : ∀ t, HasDerivAt H (J t) t) (h₄ : ∀ t, |J t| ≤ 512)
    (x y : ℝ) :
    |F y - F x - G 0 * (y-x) - (H 0 / 2) * (y^2-x^2)| ≤
      512 * (x^2 + y^2) * |y-x| := by
  let g (t : ℝ) := G t - G 0 - H 0 * t
  let f (t : ℝ) := F t - G 0 * t - H 0 / 2 * t^2
  have hg (t : ℝ) : HasDerivAt g (H t - H 0) t :=
    ((h₂ t).sub_const (G 0)).sub (hasDerivAt_const_mul (H 0))
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    refine (((h₁ t).sub (hasDerivAt_const_mul (G 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (H 0 / 2))).congr_deriv ?_
    unfold g
    push_cast
    ring
  let B := max |x| |y|
  have hx : |x| ≤ B := le_max_left _ _
  have hy : |y| ≤ B := le_max_right _ _
  have hn : |(0 : ℝ)| ≤ B := (abs_zero.le.trans (abs_nonneg _)).trans hx
  have hh (t : ℝ) (ht : |t| ≤ B) : |H t - H 0| ≤ 512 * B := by
    simpa only [sub_zero] using
      (lip h₃ (fun u _ => h₄ u) hn ht).trans
        (mul_le_mul_of_nonneg_left (show |t-0| ≤ B by simpa using ht) (by norm_num))
  have ht (t : ℝ) (hu : |t| ≤ B) : |g t| ≤ 512 * (x^2 + y^2) := by
    have hb : B^2 ≤ x^2 + y^2 := by
      unfold B
      rcases le_total |x| |y| with h | h
      · rw [max_eq_right h, sq_abs]
        exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [max_eq_left h, sq_abs]
        exact le_add_of_nonneg_right (sq_nonneg _)
    have hz := lip hg hh hn hu
    rw [show g 0 = 0 by simp [g], sub_zero, sub_zero] at hz
    have hp : 0 ≤ B := (abs_nonneg _).trans hx
    nlinarith [mul_le_mul_of_nonneg_left hu hp]
  rw [show F y - F x - G 0 * (y-x) - H 0 / 2 * (y^2-x^2) = f y - f x by unfold f; ring]
  exact lip hf ht hx hy

/-- The coupled Taylor bound. The right side vanishes to first order
in the distance between the variables, even when both are large. -/
theorem taylor {F : ℝ → ℝ} (h : Smooth F) {c b : ℝ} (hc : 0 ≤ c) (hb : c ≤ b) :
    ∃ A B : ℝ, ∀ x y : ℝ,
    |F (c*y) - F (c*x) - A*(y-x) - B*(y^2-x^2)| ≤
      (512 * b^3) * ((x^2 + y^2) * |y-x|) := by
  obtain ⟨G,H,J,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨G 0*c, H 0/2*c^2, ?_⟩
  intro x y
  have ht := residual h₁ h₂ h₃ h₄ (c*x) (c*y)
  rw [← mul_sub, abs_mul, abs_of_nonneg hc] at ht
  rw [show F (c*y) - F (c*x) - G 0*c*(y-x) - H 0/2*c^2*(y^2-x^2) =
      F (c*y) - F (c*x) - G 0*(c*(y-x)) - H 0/2*((c*y)^2-(c*x)^2) by ring]
  exact ht.trans ((show 512 * ((c*x)^2+(c*y)^2) * (c*|y-x|) =
      (512 * c^3) * ((x^2+y^2) * |y-x|) by ring).le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hc hb 3) (by norm_num)) (by positivity)))

end
end FVCompare
