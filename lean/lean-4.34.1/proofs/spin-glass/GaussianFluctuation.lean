module

public import FiniteField
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

/-!
# A mean absolute fluctuation bound for finite Gaussian inputs

Rotate two independent inputs by a quarter turn. At each intermediate
angle the derivative is a scalar projection of a fresh Gaussian, so its
expected absolute value is at most the norm bound on the gradient.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
namespace FiniteField
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev GSpace (I : Type) := I → ℝ
private abbrev GPair (I : Type) := GSpace I × GSpace I

private def turn (t : ℝ) : GPair I →L[ℝ] GPair I :=
  let a := ContinuousLinearMap.fst ℝ (GSpace I) (GSpace I)
  let b := ContinuousLinearMap.snd ℝ (GSpace I) (GSpace I)
  (cos t • a + sin t • b).prod ((-sin t) • a + cos t • b)

omit [Fintype I] [DecidableEq I] in
private theorem turn_apply (t : ℝ) (z : GPair I) :
    turn t z = (cos t • z.1 + sin t • z.2, (-sin t) • z.1 + cos t • z.2) := rfl

omit [Fintype I] [DecidableEq I] in
private theorem char_scalar (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L =
      Complex.exp (-(L 1 : ℂ) ^ 2 / 2) := by
  have he : charFunDual (gaussianReal 0 1) L = charFun (gaussianReal 0 1) (L 1) := by
    rw [charFunDual_apply, charFun_apply_real]
    congr 1
    funext x
    have hx : L x = L 1 * x := by
      simpa [smul_eq_mul, mul_comm] using L.map_smul x (1 : ℝ)
    rw [hx, Complex.ofReal_mul]
  rw [he, charFun_gaussianReal]
  simp
  ring_nf

private theorem char_std (L : StrongDual ℝ (GSpace I)) :
    charFunDual (std I) L =
      ∏ i, Complex.exp (-(L (Pi.single i 1) : ℂ) ^ 2 / 2) := by
  unfold std GaussianMeasure.product
  rw [charFunDual_pi]
  exact Finset.prod_congr rfl fun i _ => char_scalar _

/-- Orthogonal mixing preserves the full joint law, including independence. -/
theorem gaussian_rotation (t : ℝ) :
    MeasurePreserving (fun z : (I → ℝ) × (I → ℝ) =>
       (cos t • z.1 + sin t • z.2, (-sin t) • z.1 + cos t • z.2))
       ((std I).prod (std I)) ((std I).prod (std I)) := by
  change MeasurePreserving (turn (I := I) t) _ _
  refine ⟨(turn t).continuous.measurable, ?_⟩
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  simp only [char_std, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, turn_apply, smul_zero, add_zero, zero_add, ← Complex.exp_add]
  let e : GSpace I := Pi.single i 1
  have h1 (c s : ℝ) : L (c • e, s • e) = c * L (e, 0) + s * L (0, e) := by
    rw [← smul_eq_mul, ← smul_eq_mul s, ← map_smul, ← map_smul, ← map_add]
    simp
  change Complex.exp (-((L (cos t • e, (-sin t) • e) : ℝ) : ℂ) ^ 2 / 2 +
      -((L (sin t • e, cos t • e) : ℝ) : ℂ) ^ 2 / 2) = _
  rw [h1, h1]
  congr 1
  have ht : (sin t : ℂ)^2 + (cos t : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  generalize (L (e, 0) : ℝ) = x
  generalize (L (0, e) : ℝ) = y
  linear_combination -((x : ℂ)^2 + (y : ℂ)^2) / 2 * ht

/-- The expected absolute value of a scalar projection is bounded by
the Euclidean length of its coefficients. -/
theorem gaussian_dot (d : I → ℝ) {C : ℝ} (hC : 0 ≤ C) (hb : ∑ i, (d i)^2 ≤ C^2) :
    Integrable (fun y => |∑ i, d i * y i|) (std I) ∧
    (∫ y, |∑ i, d i * y i| ∂std I) ≤ C := by
  let F (y : I → ℝ) := ∑ i, d i * y i
  have hy (i : I) : MemLp (fun y : I → ℝ => y i) 2 (std I) := by
    have hm := measurePreserving_eval (fun _ : I => gaussianReal 0 1) i
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hm
    simpa [std, GaussianMeasure.product] using h
  have hf : MemLp F 2 (std I) :=
    memLp_finsetSum Finset.univ (fun i _ => (hy i).const_mul (d i))
  have hfi : Integrable F (std I) := hf.integrable (by norm_num)
  have hprod (i : I) : Integrable (fun y => y i * F y) (std I) :=
    (hy i).integrable_mul hf
  have hstein (i : I) : (∫ y, y i * F y ∂std I) = d i := by
    have hd (y : I → ℝ) (t : ℝ) :
        HasDerivAt (fun s => F (Function.update y i s)) (d i) t := by
      have he (s : ℝ) : F (Function.update y i s) =
          d i * s + ∑ j ∈ Finset.univ.erase i, d j * y j := by
        unfold F
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      simp_rw [he]
      simpa using (((hasDerivAt_id' t).const_mul (d i)).add_const
        (∑ j ∈ Finset.univ.erase i, d j * y j))
    have hs := GaussianMeasure.stein_product (0 : I → ℝ) 1 i F (fun _ => d i) hd
      hfi (integrable_const _) (by simpa [std] using hprod i)
    simpa [std] using hs
  have he : (∫ y, (F y)^2 ∂std I) = ∑ i, (d i)^2 := by
    have hp (y : I → ℝ) : (F y)^2 = ∑ i, d i * (y i * F y) := by
      simp only [sq, ← mul_assoc, ← Finset.sum_mul]
      rfl
    simp_rw [hp]
    rw [integral_finsetSum _ (fun i _ => (hprod i).const_mul (d i))]
    simp_rw [integral_const_mul, hstein, sq]
  refine ⟨hfi.abs, ?_⟩
  have hv := variance_nonneg (fun y => |F y|) (std I)
  rw [variance_eq_sub (show MemLp (fun y => |F y|) 2 (std I) from hf.abs)] at hv
  simp only [Pi.pow_apply, sq_abs, he] at hv
  change (∫ y, |F y| ∂std I) ≤ C
  nlinarith

private theorem nonneg_prod_bound {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [SFinite ν]
    {f : A × B → ℝ} {C : ℝ} (hm : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (hb : ∀ x, Integrable (fun y => f (x,y)) ν ∧ (∫ y, f (x,y) ∂ν) ≤ C) :
    Integrable f (μ.prod ν) ∧
      (∫ x, ∫ y, f (x,y) ∂ν ∂μ) ≤ ∫ _x, C ∂μ := by
  have hs : AEStronglyMeasurable f (μ.prod ν) := hm.aestronglyMeasurable
  have he (x : A) : ‖∫ y, f (x,y) ∂ν‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun y => hn (x,y)))]
    exact (hb x).2
  have h : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ :=
    .of_bound hs.integral_prod_right' C (ae_of_all _ he)
  refine ⟨(integrable_prod_iff hs).mpr ⟨ae_of_all _ (fun x => (hb x).1), ?_⟩,
    integral_mono h (integrable_const _) (fun x => (hb x).2)⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
  exact h

private def slopeAbs (d : GSpace I → GSpace I) (z : GPair I) : ℝ :=
  |∑ i, d z.1 i * z.2 i|

private theorem rotated_mean (d : GSpace I → GSpace I) (hd : Continuous d)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ∑ i, (d x i)^2 ≤ C^2) (t : ℝ) :
    Integrable (fun z => slopeAbs d (turn t z)) ((std I).prod (std I)) ∧
      (∫ z, slopeAbs d (turn t z) ∂(std I).prod (std I)) ≤ C := by
  have hm : Measurable (slopeAbs d) := by unfold slopeAbs; fun_prop
  have h := nonneg_prod_bound (μ := std I) (ν := std I) hm
    (fun _ => abs_nonneg _) (fun x => gaussian_dot (d x) hC (hb x))
  have hp : MeasurePreserving (turn (I := I) t) ((std I).prod (std I))
      ((std I).prod (std I)) := gaussian_rotation t
  refine ⟨hp.integrable_comp_of_integrable h.1, ?_⟩
  have he := integral_map (μ := (std I).prod (std I)) hp.measurable.aemeasurable (f := slopeAbs d) hm.aestronglyMeasurable
  rw [hp.map_eq] at he
  rw [← he, integral_prod _ h.1]
  simpa using h.2

omit [DecidableEq I] in
private theorem along_turn (g : (I → ℝ) → ℝ) (d : (I → ℝ) → I → ℝ) (hd : Continuous d)
    (hdg : ∀ (x : ℝ → I → ℝ) (t : ℝ) (y : I → ℝ),
      (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
        HasDerivAt (fun s => g (x s)) (∑ i, d (x t) i * y i) t)
    (z : GPair I) :
    |g z.1 - g z.2| ≤ ∫ t in Set.Ioc 0 (π / 2), slopeAbs d (turn t z) := by
  let F (t : ℝ) := g (turn t z).1
  let D (t : ℝ) := ∑ i, d (turn t z).1 i * (turn t z).2 i
  have hc : Continuous D := by unfold D; simp only [turn_apply]; fun_prop
  have h (t : ℝ) : HasDerivAt F (D t) t := by
    refine hdg (fun s => (turn s z).1) t (turn t z).2 (fun i => ?_)
    exact ((Real.hasDerivAt_cos t).mul_const (z.1 i)).add
      ((Real.hasDerivAt_sin t).mul_const (z.2 i))
  have ht : (0:ℝ) ≤ π/2 := by linarith [Real.pi_pos]
  have hx := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := D) ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable 0 (π / 2)), intervalIntegral.integral_of_le ht] at hx
  have h0 : F 0 = g z.1 := by simp [F, turn_apply]
  have h1 : F (π / 2) = g z.2 := by simp [F, turn_apply]
  rw [h0, h1, abs_sub_comm] at hx
  exact hx

/-- Gaussian mean absolute fluctuation by integrating a quarter rotation.
The derivative hypothesis allows evaluation on any scalar path. -/
theorem gaussian_fluctuation (g : (I → ℝ) → ℝ) (d : (I → ℝ) → I → ℝ)
    (hg : Integrable g (std I)) (hd : Continuous d)
    (hdg : ∀ (x : ℝ → I → ℝ) (t : ℝ) (y : I → ℝ),
      (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
        HasDerivAt (fun s => g (x s)) (∑ i, d (x t) i * y i) t)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ∑ i, (d x i)^2 ≤ C^2) :
    (∫ x, |g x - ∫ y, g y ∂std I| ∂std I) ≤ 2*C := by
  let μ := (std I).prod (std I)
  let ν := volume.restrict (Set.Ioc 0 (π / 2))
  let G (z : GPair I) := |g z.1 - g z.2|
  have hG : Integrable G μ := ((hg.comp_fst _).sub (hg.comp_snd _)).abs
  have hpair :
      (∫ x, |g x - ∫ y, g y ∂std I| ∂std I) ≤ ∫ z, G z ∂μ := by
    rw [integral_prod G hG]
    refine integral_mono (hg.sub (integrable_const _ )).abs hG.integral_prod_left
      (fun x => ?_)
    have h := abs_integral_le_integral_abs (f := fun y => g x - g y) (μ := std I)
    rw [integral_sub (integrable_const _) hg, integral_const, probReal_univ, one_smul] at h
    exact h
  let A (p : ℝ × GPair I) := slopeAbs d (turn p.1 p.2)
  have hm : Measurable A := by unfold A slopeAbs; simp only [turn_apply]; fun_prop
  have ht := nonneg_prod_bound (μ := ν) (ν := μ) hm (fun _ => abs_nonneg _)
    (rotated_mean d hd hC hb)
  refine hpair.trans ?_
  have h1 : (∫ z, G z ∂μ) ≤ ∫ z, ∫ t, A (t,z) ∂ν ∂μ :=
    integral_mono hG ht.1.integral_prod_right (fun z => along_turn g d hd hdg z)
  have h2 := integral_integral_swap (μ := ν) (ν := μ)
    (f := fun t z => A (t,z)) ht.1
  rw [h2] at ht
  refine h1.trans (ht.2.trans ?_)
  have hpos : (0:ℝ) ≤ π/2 := by linarith [Real.pi_pos]
  change (∫ _ in Set.Ioc 0 (π / 2), C) ≤ 2*C
  rw [← intervalIntegral.integral_of_le hpos, intervalIntegral.integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hC

end
end FiniteField
