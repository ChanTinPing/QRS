module

public import SharpHotPoincare
public import GaussianFloor
@[expose] public section

/-! # Conditional Poincaré on a chosen coordinate set -/

namespace SharpHot
open MeasureTheory ProbabilityTheory Real GaussianFloor FiniteField PowerTilt
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem odd_mean (g : (I → ℝ) → ℝ) (hgc : Continuous g) (ho : ∀ x, g (-x) = -g x) :
    (∫ x, g x ∂std I) = 0 := by
  let h (_i : I) (x : ℝ) := -x
  have he : (std I).map (fun x => -x) = std I := by
    change (Measure.pi (fun _ : I => gaussianReal 0 1)).map (fun x i => h i (x i)) =
      Measure.pi (fun _ : I => gaussianReal 0 1)
    rw [Measure.pi_map_pi (f := h) (by intro i; unfold h; fun_prop)]
    simp only [h, gaussianReal_map_neg, neg_zero]
  have hm := integral_map (μ := std I) (φ := fun x => -x)
    (f := g) (by fun_prop) (hgc.measurable.aestronglyMeasurable)
  rw [he] at hm
  simp_rw [ho,integral_neg] at hm
  linarith

private theorem whole_odd (g : (I → ℝ) → ℝ) (d : (I → ℝ) → I → ℝ)
    (hgc : Continuous g) (hd : Continuous d) (hgb : ∀ x, |g x| ≤ 1)
    (hdb : ∀ x, ∑ i, (d x i)^2 ≤ 1)
    (hg : Integrable (fun x => g x ^ 2) (std I))
    (hdg : ∀ (x : ℝ → I → ℝ) (t : ℝ) (y : I → ℝ),
      (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
      HasDerivAt (fun s => g (x s)) (∑ i, d (x t) i * y i) t)
    (ho : ∀ x, g (-x) = -g x) :
    (∫ x, g x ^ 2 ∂std I) ≤ ∫ x, ∑ i, (d x i)^2 ∂std I := by
  let M : Smooth I := {
    g := fun x => (g x + 1)/2
    d := fun x i => d x i / 2
    cont := by fun_prop
    dcont := by fun_prop
    range := fun x => by
      have hx := abs_le.mp (hgb x)
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    unit := fun x => by
      simp only [div_pow, ← Finset.sum_div]
      linarith [hdb x]
    diff := fun x t y hy => by
      refine (((hdg x t y hy).add_const 1).div_const 2).congr_deriv ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  have h := poincare M
  have hg' : Integrable g (std I) := Integrable.of_bound hgc.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgb x)
  have he : (∫ x, M.g x ∂std I) = 1/2 := by
    change (∫ x, (g x + 1)/2 ∂std I) = _
    rw [integral_div, integral_add hg' (integrable_const _), integral_const,
      probReal_univ, one_smul, odd_mean g hgc ho, zero_add]
  have he' : (∫ x, M.g x ^ 2 ∂std I) = ((∫ x, g x ^ 2 ∂std I) + 1)/4 := by
    have hi' : Integrable (fun x => g x^2 + 2*g x) (std I) := hg.add (hg'.const_mul 2)
    have hh (x) : M.g x ^ 2 = (g x ^ 2 + 2*g x + 1)/4 := by dsimp [M]; ring
    simp_rw [hh]
    rw [integral_div, integral_add hi' (integrable_const _), integral_const,
      integral_add hg (hg'.const_mul 2), integral_const_mul, odd_mean g hgc ho,
      probReal_univ, one_smul]
    ring
  have hj : (∫ x, energy M x ∂std I) = (∫ x, ∑ i, (d x i)^2 ∂std I) / 4 := by
    simp only [energy, M, div_pow, ← Finset.sum_div, integral_div]
    norm_num
  rw [he,he',hj] at h
  linarith

private def combine (m : I → Bool) (p : (I → ℝ) × (I → ℝ)) (i : I) :=
  if m i then p.2 i else p.1 i

omit [DecidableEq I] in
private theorem combine_preserving (m : I → Bool) :
    MeasurePreserving (combine m) ((std I).prod (std I)) (std I) := by
  let a (i : I) : ℝ := if m i then 0 else 1
  let b (i : I) : ℝ := if m i then 1 else 0
  have he : combine m = (mix a b : _ → _) := by
    funext z i
    simp only [combine, mix_apply, Pi.add_apply, diag_apply, a, b]
    split <;> simp
  have h₀ : ⇑(diag (fun _ : I => 1)) = id := by
    funext x i
    simp [diag_apply]
  rw [he]
  refine ⟨(mix a b).continuous.measurable, ?_⟩
  have h := split_law (c := fun _ : I => 1) (a := a) (b := b)
    (by intro i; unfold a b; split <;> norm_num)
  rw [← h, h₀, Measure.map_id]

/-- An odd statistic under a coordinate sign change satisfies an L²
bound using only the derivatives in the coordinates being changed. -/
theorem gaussian_odd (m : I → Bool) (g : (I → ℝ) → ℝ) (d : (I → ℝ) → I → ℝ)
    (hgc : Continuous g) (hgb : ∀ x, |g x| ≤ 1)
    (hdb : ∀ x, (∑ i, if m i then (d x i)^2 else 0) ≤ 1)
    (hg : Integrable (fun x => g x ^ 2) (std I)) (hd : Continuous d)
    (hi : Integrable (fun x => ∑ i, if m i then (d x i)^2 else 0) (std I))
    (hdg : ∀ (x : ℝ → I → ℝ) (t : ℝ) (y : I → ℝ),
      (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
      HasDerivAt (fun s => g (x s)) (∑ i, d (x t) i * y i) t)
    (ho : ∀ x, g (fun i => if m i then -x i else x i) = -g x) :
    (∫ x, g x ^ 2 ∂std I) ≤ ∫ x, ∑ i, if m i then (d x i)^2 else 0 ∂std I := by
  have hp := combine_preserving m
  have hgi := hp.integrable_comp_of_integrable hg
  have hii := hp.integrable_comp_of_integrable hi
  simp only [Function.comp_def] at hgi hii
  conv =>
    lhs
    rw [← hp.map_eq]
  conv =>
    rhs
    rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hg.aestronglyMeasurable),
    integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable),
    integral_prod _ hgi, integral_prod _ hii]
  refine integral_mono_ae hgi.integral_prod_left hii.integral_prod_left ?_
  filter_upwards [hgi.prod_right_ae] with x hgx
  let G (y : I → ℝ) := g (combine m (x,y))
  let D (y : I → ℝ) (i : I) := if m i then d (combine m (x,y)) i else 0
  have hc : Continuous D := by
    apply continuous_pi
    intro i
    have hu : Continuous (fun y : I → ℝ => combine m (x,y)) := by
      apply continuous_pi
      intro j
      unfold combine
      split <;> fun_prop
    unfold D
    split <;> fun_prop
  have he (y : I → ℝ) : (∑ i, (D y i)^2) =
      ∑ i, if m i then (d (combine m (x,y)) i)^2 else 0 := by
    exact Finset.sum_congr rfl fun i _ => by unfold D; split <;> simp
  change (∫ y, G y ^ 2 ∂std I) ≤
    ∫ y, ∑ i, if m i then (d (combine m (x,y)) i)^2 else 0 ∂std I
  simp_rw [← he]
  have hu : Continuous (fun y : I → ℝ => combine m (x,y)) := by
    apply continuous_pi
    intro j
    unfold combine
    split <;> fun_prop
  refine whole_odd G D (hgc.comp hu) hc (fun y => hgb _) ?_ hgx ?_ ?_
  · intro y
    rw [he]
    exact hdb _
  · intro z t y hy
    have hz (i : I) : HasDerivAt (fun s => combine m (x,z s) i)
        (if m i then y i else 0) t := by
      unfold combine
      split
      · exact hy i
      · exact hasDerivAt_const _ _
    refine (hdg (fun s => combine m (x,z s)) t _ hz).congr_deriv ?_
    exact Finset.sum_congr rfl fun i _ => by unfold D; split <;> simp
  · intro y
    unfold G
    rw [← ho]
    congr 1
    funext i
    unfold combine
    split <;> rfl

end
end SharpHot
