module

public import SharpHotGraph
@[expose] public section

/-! # The individual two-point inequality at arbitrary variance -/

namespace SharpHot
open ProbabilityTheory MeasureTheory SpinChain SpinChain.Hot GaussianFloor FiniteField
noncomputable section

/-- Scale both the function and its derivative before applying the normalized
conditional Gaussian Poincaré estimate. No smallness of the derivative is needed. -/
theorem gaussian_odd_bounded {I : Type} [Fintype I] [DecidableEq I]
    (m : I → Bool) (g : (I → ℝ) → ℝ) (d : (I → ℝ) → I → ℝ)
    (hgc : Continuous g) (hgb : ∀ x, |g x| ≤ 1) {C : ℝ}
    (hdb : ∀ x, (∑ i, if m i then (d x i)^2 else 0) ≤ C)
    (hg : Integrable (fun x => g x ^ 2) (std I)) (hd : Continuous d)
    (hi : Integrable (fun x => ∑ i, if m i then (d x i)^2 else 0) (std I))
    (hdg : ∀ (x : ℝ → I → ℝ) (t : ℝ) (y : I → ℝ),
      (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
      HasDerivAt (fun s => g (x s)) (∑ i, d (x t) i * y i) t)
    (ho : ∀ x, g (fun i => if m i then -x i else x i) = -g x) :
    (∫ x, g x ^ 2 ∂std I) ≤ ∫ x, ∑ i, if m i then (d x i)^2 else 0 ∂std I := by
  let a := 1 + |C|
  have ha : 0 < a := by unfold a; positivity
  have hC : C ≤ a^2 := by
    unfold a
    nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg |C|]
  have he (x : I → ℝ) : (∑ i, if m i then (d x i / a)^2 else 0) =
      (∑ i, if m i then (d x i)^2 else 0) / a^2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp [div_pow]
  refine (div_le_div_iff_of_pos_right (pow_pos ha 2)).mp ?_
  rw [← integral_div, ← integral_div]
  simp only [← he, ← div_pow]
  refine gaussian_odd m (fun x => g x / a) (fun x i => d x i / a)
    (hgc.div_const _) (fun x => ?_) (fun x => ?_) ?_ ?_ ?_ ?_ ?_
  · rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
    exact (hgb x).trans (le_add_of_nonneg_right (abs_nonneg _))
  · rw [he,div_le_iff₀ (pow_pos ha 2), one_mul]
    exact (hdb x).trans hC
  · simp only [div_pow]
    exact hg.div_const _
  · apply continuous_pi
    intro i
    exact ((continuous_apply i).comp hd).div_const _
  · simp only [he]
    exact hi.div_const _
  · intro x t y h
    refine ((hdg x t y h).div_const a).congr_deriv ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro x
    rw [ho,neg_div]

variable {L : ℕ} (c : Input L) (x y : Fin L)

theorem individual (h : x ≠ y) :
    square c x y ≤ 2 * ∑ j, weight c x j * (square c j y + square c x y) := by
  have hm (i : Fin L) (g : Input L) : corr c i y g ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (corr_abs c i y g)
  have hb (g : Input L) : restricted c x y g ≤ ∑ j, 4*weight c x j := by
    refine (restricted_le c x y g).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (mul_le_mul_of_nonneg_left (add_le_add (hm j g) (hm x g))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (weight_nn c x j))).trans ?_
    exact le_of_eq (by ring)
  have ho := gaussian_odd_bounded (star x) (corr c x y) (Hot.grad c x y)
    (corr_cont c x y) (corr_abs c x y) hb (corr_sq_int c x y) (grad_cont c x y)
    (restricted_int c x y) (grad_diff c x y) (corr_odd c x y h)
  have hu := integral_mono (restricted_int c x y) (upper_int c x y) (restricted_le c x y)
  refine ho.trans (hu.trans_eq ?_)
  have hh (j : Fin L) : Integrable (fun g =>
      2 * weight c x j * (corr c j y g ^ 2 + corr c x y g ^ 2)) (std (Edge L)) :=
    ((corr_sq_int c j y).add (corr_sq_int c x y)).const_mul _
  unfold upper
  rw [integral_finsetSum _ (fun j _ => hh j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_add (corr_sq_int c j y) (corr_sq_int c x y)]
  unfold square
  ring

/-- Average over the star of x with arbitrary fixed Gaussian inputs elsewhere. -/
theorem conditional_zero (h : x ≠ y) (g : Input L) :
    (∫ z, corr c x y (fun e => if star x e then z e else g e) ∂std (Edge L)) = 0 := by
  let f (z : Input L) := corr c x y (fun e => if star x e then z e else g e)
  have hc : Continuous f := by
    refine (corr_cont c x y).comp (f := fun (z : Input L) e => if star x e then z e else g e) ?_
    apply continuous_pi
    intro e
    split <;> fun_prop
  have ho (z : Input L) : f (-z) = -f z := by
    unfold f
    rw [← corr_odd c x y h]
    congr 1
    funext e
    split <;> rfl
  let u (_ : Edge L) (t : ℝ) := -t
  have he : (std (Edge L)).map (fun z => -z) = std (Edge L) := by
    change (Measure.pi (fun _ : Edge L => gaussianReal 0 1)).map
      (fun z e => u e (z e)) = Measure.pi (fun _ : Edge L => gaussianReal 0 1)
    rw [Measure.pi_map_pi (f := u) (by intro e; unfold u; fun_prop)]
    simp only [u, gaussianReal_map_neg, neg_zero]
  have hm := integral_map (μ := std (Edge L)) (φ := fun z => -z)
    (f := f) (by fun_prop) hc.measurable.aestronglyMeasurable
  rw [he] at hm
  simp_rw [ho, integral_neg] at hm
  change (∫ z, f z ∂std (Edge L)) = 0
  linarith

/-- Derivative in one specified Gaussian input, in either orientation. -/
theorem edge_slope (g : Input L) (e : Edge L) (j : Fin L)
    (he : e = (x,j) ∨ e = (j,x)) :
    HasDerivAt (fun t : ℝ => corr c x y (fun u => if u = e then g u + t else g u))
      (c e * (corr c j y g - corr c x y g * corr c x j g)) 0 := by
  let z (t : ℝ) (u : Edge L) := if u = e then g u + t else g u
  let v (u : Edge L) : ℝ := if u = e then 1 else 0
  have hz (u : Edge L) : HasDerivAt (fun t => z t u) (v u) 0 := by
    unfold z v
    split
    · exact (hasDerivAt_id' (0 : ℝ)).const_add _
    · exact hasDerivAt_const _ _
  have h0 : z 0 = g := by funext u; simp [z]
  have h (s : Spin L) : bond s (x,y) * bond s e = bond s (j,y) := by
    have hs : sign s x ^ 2 = 1 := by rw [← sq_abs, abs_sign, one_pow]
    rcases he with rfl | rfl <;> simp only [bond] <;>
      linear_combination (sign s y * sign s j) * hs
  have hr : corr c e.1 e.2 g = corr c x j g := by
    rcases he with rfl | rfl
    · rfl
    · unfold corr
      simp only [bond, mul_comm (sign _ j)]
  refine (grad_diff c x y z 0 v hz).congr_deriv ?_
  rw [h0]
  simp only [v, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold Hot.grad
  simp_rw [h,hr]
  rfl

end
end SharpHot
