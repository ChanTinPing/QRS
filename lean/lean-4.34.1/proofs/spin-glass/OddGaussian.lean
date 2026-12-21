module

public import GaussianFluctuation
public import GaussianFloor
@[expose] public section

/-!
# Gaussian second-moment inequality for a coordinate reflection

If reflecting a prescribed subset of the inputs negates a statistic,
a half-circle rotation controls its second moment by the expected squared
gradient in the reflected coordinates alone.
-/

namespace FiniteField

open MeasureTheory ProbabilityTheory Real GaussianFloor
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem gaussian_dot_sq (d : I → ℝ) :
    Integrable (fun y => (∑ i, d i * y i)^2) (std I) ∧
    (∫ y, (∑ i, d i * y i)^2 ∂std I) = ∑ i, (d i)^2 := by
  let F (y : I → ℝ) := ∑ i, d i * y i
  have h (i : I) : MemLp (fun r : ℝ => d i * r) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul (d i)
  have hy (i : I) : MemLp (fun y => d i * y i) 2 (std I) :=
    (h i).comp_measurePreserving (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i)
  have hf : MemLp F 2 (std I) := memLp_finsetSum Finset.univ (fun i _ => hy i)
  refine ⟨hf.integrable_sq, ?_⟩
  have h0 : (∫ y, F y ∂std I) = 0 := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => (hy i).integrable (by norm_num))]
    simp only [integral_const_mul, std, GaussianMeasure.product, integral_eval,
      integral_id_gaussianReal, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hv := variance_sum_pi (μ := fun _ : I => gaussianReal 0 1)
    (X := fun i r => d i * r) h
  have he : (∑ i, fun y : I → ℝ => d i * y i) = F := by
    ext y
    simp only [Finset.sum_apply, F]
  rw [he] at hv
  have hvd (i : I) : Var[fun r => d i * r; gaussianReal 0 1] = d i ^ 2 := by
    rw [variance_const_mul (d i) (fun r => r), variance_fun_id_gaussianReal,
      NNReal.coe_one, mul_one]
  simp_rw [hvd] at hv
  change Var[F; std I] = _ at hv
  rw [variance_eq_sub hf, h0] at hv
  simpa only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), sub_zero] using hv

private theorem half_circle (F D : ℝ → ℝ) (hd : Continuous D)
    (hf : ∀ t, HasDerivAt F (D t) t) (he : F π = -F 0) :
    F 0 ^ 2 ≤ ∫ t in Set.Ioc 0 π, D t ^ 2 := by
  let ν := volume.restrict (Set.Ioc 0 π)
  have h₁ : Integrable D ν := (hd.intervalIntegrable 0 π).1
  have h₂ : Integrable (fun t => D t ^ 2) ν := ((hd.pow 2).intervalIntegrable 0 π).1
  have hs : (∫ t, D t ∂ν) = -2 * F 0 := by
    unfold ν
    rw [← intervalIntegral.integral_of_le pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
        (hd.intervalIntegrable 0 π), he]
    ring
  have h : 0 ≤ ∫ t, (D t ^ 2 + F 0 * D t + (F 0 / 2)^2) ∂ν :=
    integral_nonneg fun t => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (D t + F 0 / 2)]
  have hπ : ν.real Set.univ = π := by
    simp only [ν, Measure.real, Measure.restrict_apply_univ]
    rw [← Measure.real, Real.volume_real_Ioc, sub_zero, max_eq_left pi_pos.le]
  have ha : Integrable (fun t => D t ^ 2 + F 0 * D t) ν := h₂.add (h₁.const_mul _)
  rw [integral_add ha (integrable_const _),
    integral_add h₂ (h₁.const_mul _), integral_const_mul, hs, integral_const, hπ,
    smul_eq_mul] at h
  change _ ≤ ∫ t, D t ^ 2 ∂ν
  nlinarith [mul_le_mul_of_nonneg_right pi_le_four (sq_nonneg (F 0))]

private theorem prod_eq {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {f : A × B → ℝ} {g : A → ℝ} (hm : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (hg : Integrable g μ)
    (h : ∀ x, Integrable (fun y => f (x,y)) ν ∧ (∫ y, f (x,y) ∂ν) = g x) :
    Integrable f (μ.prod ν) ∧ (∫ p, f p ∂μ.prod ν) = ∫ x, g x ∂μ := by
  have hi : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (h x).1), ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _), fun x => (h x).2]
    exact hg
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp only [fun x => (h x).2]

private def rot (t : ℝ) (z : (I → ℝ) × (I → ℝ)) :=
  (cos t • z.1 + sin t • z.2, (-sin t) • z.1 + cos t • z.2)

private def sqSlope (d : (I → ℝ) → (I → ℝ)) (z : (I → ℝ) × (I → ℝ)) :=
  (∑ i, d z.1 i * z.2 i)^2

private theorem slope_mean (d : (I → ℝ) → (I → ℝ)) (hd : Continuous d)
    (hi : Integrable (fun x => ∑ i, (d x i)^2) (std I)) (t : ℝ) :
    Integrable (fun z => sqSlope d (rot t z)) ((std I).prod (std I)) ∧
    (∫ z, sqSlope d (rot t z) ∂(std I).prod (std I)) = ∫ x, ∑ i, (d x i)^2 ∂std I := by
  have hm : Measurable (sqSlope d) := by unfold sqSlope; fun_prop
  have h := prod_eq (ν := std I) hm (fun _ => sq_nonneg _) hi
    (fun x => gaussian_dot_sq (d x))
  have hp : MeasurePreserving (rot (I := I) t) ((std I).prod (std I))
      ((std I).prod (std I)) := gaussian_rotation t
  refine ⟨hp.integrable_comp_of_integrable h.1, ?_⟩
  have he := integral_map (μ := (std I).prod (std I))
    hp.measurable.aemeasurable (f := sqSlope d) hm.aestronglyMeasurable
  rw [hp.map_eq] at he
  rw [← he, h.2]

private theorem odd_sq (g : (I → ℝ) → ℝ) (d : (I → ℝ) → (I → ℝ))
    (hg : Integrable (fun x => g x ^ 2) (std I)) (hd : Continuous d)
    (hi : Integrable (fun x => ∑ i, (d x i)^2) (std I))
    (hdg : ∀ (x : ℝ → (I → ℝ)) (t : ℝ) (y : (I → ℝ)),
      (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
      HasDerivAt (fun s => g (x s)) (∑ i, d (x t) i * y i) t)
    (ho : ∀ x, g (-x) = -g x) :
    (∫ x, g x ^ 2 ∂std I) ≤ 4 * ∫ x, ∑ i, (d x i)^2 ∂std I := by
  let μ := (std I).prod (std I)
  let ν := volume.restrict (Set.Ioc 0 π)
  let A (p : ℝ × (I → ℝ) × (I → ℝ)) := sqSlope d (rot p.1 p.2)
  have hm : Measurable A := by unfold A sqSlope rot; fun_prop
  have ht := prod_eq (μ := ν) (ν := μ) hm (fun _ => sq_nonneg _)
    (integrable_const (∫ x, ∑ i, (d x i)^2 ∂std I)) (slope_mean d hd hi)
  have hpi : ν.real Set.univ = π := by
    simp only [ν, Measure.real, Measure.restrict_apply_univ]
    rw [← Measure.real, Real.volume_real_Ioc, sub_zero, max_eq_left pi_pos.le]
  have ht' := ht.2
  rw [integral_prod_symm _ ht.1, integral_const, hpi, smul_eq_mul] at ht'
  have h (z : (I → ℝ) × (I → ℝ)) :
      g z.1 ^ 2 ≤ ∫ t, A (t,z) ∂ν := by
    let F (t : ℝ) := g (rot t z).1
    let D (t : ℝ) := ∑ i, d (rot t z).1 i * (rot t z).2 i
    have hc : Continuous D := by unfold D rot; fun_prop
    have hD (t : ℝ) : HasDerivAt F (D t) t := by
      refine hdg (fun s => (rot s z).1) t (rot t z).2 (fun i => ?_)
      exact ((Real.hasDerivAt_cos t).mul_const (z.1 i)).add
        ((Real.hasDerivAt_sin t).mul_const (z.2 i))
    have h₀ : F 0 = g z.1 := by simp [F, rot]
    have h₁ : F π = -F 0 := by rw [h₀]; simp [F, rot, ho]
    rw [← h₀]
    exact half_circle F D hc hD h₁
  have hu := integral_mono (hg.comp_fst (std I)) ht.1.integral_prod_right h
  rw [ht', integral_prod _ (hg.comp_fst _)] at hu
  simp only [integral_const, probReal_univ, one_smul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right pi_le_four
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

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
    (hg : Integrable (fun x => g x ^ 2) (std I)) (hd : Continuous d)
    (hi : Integrable (fun x => ∑ i, if m i then (d x i)^2 else 0) (std I))
    (hdg : ∀ (x : ℝ → I → ℝ) (t : ℝ) (y : I → ℝ),
      (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
      HasDerivAt (fun s => g (x s)) (∑ i, d (x t) i * y i) t)
    (ho : ∀ x, g (fun i => if m i then -x i else x i) = -g x) :
    (∫ x, g x ^ 2 ∂std I) ≤ 4 * ∫ x, ∑ i, if m i then (d x i)^2 else 0 ∂std I := by
  have hp := combine_preserving m
  have hgi := hp.integrable_comp_of_integrable hg
  have hii := hp.integrable_comp_of_integrable hi
  simp only [Function.comp_def] at hgi hii
  conv =>
    lhs
    rw [← hp.map_eq]
  conv =>
    rhs
    rhs
    rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hg.aestronglyMeasurable),
    integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable),
    integral_prod _ hgi, integral_prod _ hii, ← integral_const_mul]
  refine integral_mono_ae hgi.integral_prod_left (hii.integral_prod_left.const_mul 4) ?_
  filter_upwards [hgi.prod_right_ae, hii.prod_right_ae] with x hgx hix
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
  have hD : Integrable (fun y => ∑ i, (D y i)^2) (std I) := by
    simp_rw [he]
    exact hix
  change (∫ y, G y ^ 2 ∂std I) ≤
    4 * ∫ y, ∑ i, if m i then (d (combine m (x,y)) i)^2 else 0 ∂std I
  simp_rw [← he]
  refine odd_sq G D hgx hc hD ?_ ?_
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
end FiniteField
