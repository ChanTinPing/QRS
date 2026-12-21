module

public import FiniteField
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
@[expose] public section

/-!
# Extracting a linear Gaussian field from independent edge couplings

All coordinates remain in the index type, with zero signal amplitude on
unused edges. This makes the split apply to any rectangle, including
when the residual variance vanishes on some coordinates.
-/

namespace GaussianFloor

open MeasureTheory ProbabilityTheory FiniteField Real
noncomputable section

variable {I U : Type} [Fintype I] [Fintype U]

abbrev Field (I : Type) := I → ℝ

def diag (c : I → ℝ) : Field I →L[ℝ] Field I :=
  ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj i

def mix (a b : I → ℝ) : (Field I × Field I) →L[ℝ] Field I :=
  (diag a).comp (ContinuousLinearMap.fst ℝ _ _) +
    (diag b).comp (ContinuousLinearMap.snd ℝ _ _)

section Diagonal
omit [Fintype I]

theorem diag_apply (c x : I → ℝ) (i : I) : diag c x i = c i * x i := rfl

theorem mix_apply (a b : I → ℝ) (p : Field I × Field I) :
    mix a b p = diag a p.1 + diag b p.2 := rfl

private theorem diag_single [DecidableEq I] (c : I → ℝ) (i : I) :
    diag c (Pi.single i 1) = c i • Pi.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [diag_apply]
  · simp [diag_apply, Pi.single_eq_of_ne h]

end Diagonal

private theorem scalar_cf (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-(L 1 : ℂ)^2 / 2) := by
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

private theorem std_cf [DecidableEq I] (L : StrongDual ℝ (Field I)) :
    charFunDual (std I) L = ∏ i, Complex.exp (-(L (Pi.single i 1) : ℂ)^2 / 2) := by
  unfold std GaussianMeasure.product
  rw [charFunDual_pi]
  exact Finset.prod_congr rfl fun i _ => scalar_cf _

/-- Coordinatewise variance splitting, as an equality of measures. -/
theorem split_law {c a b : I → ℝ} (h : ∀ i, c i ^ 2 = a i ^ 2 + b i ^ 2) :
    (std I).map (diag c) = ((std I).prod (std I)).map (mix a b) := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_map, charFunDual_prod]
  simp only [std_cf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, mix_apply, map_zero, zero_add, add_zero, diag_single,
    map_smul, smul_eq_mul, Complex.ofReal_mul, ← Complex.exp_add]
  congr 1
  have he : (c i : ℂ)^2 = (a i : ℂ)^2 + (b i : ℂ)^2 := by exact_mod_cast h i
  rw [mul_pow, he]
  ring

variable {p : U → ℝ} {A B : U → I → ℝ} {v : ℝ}

private theorem twice {f g h : U → ℝ} (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (he : ∀ u, h u = f u + v * g u) :
    Covariance.law p h 1 = Covariance.law (Covariance.law p f 1) g v := by
  have hr (u : U) : Covariance.ray (Covariance.law p f 1) g v u =
      Covariance.ray p h 1 u / Covariance.norm p f 1 := by
    rw [Covariance.ray, Covariance.law, Covariance.ray, Covariance.ray,
      one_mul, one_mul, he u, exp_add]
    ring
  have ht : Covariance.norm (Covariance.law p f 1) g v =
      Covariance.norm p h 1 / Covariance.norm p f 1 := by
    unfold Covariance.norm
    simp only [hr, ← Finset.sum_div]
    rfl
  funext u
  rw [Covariance.law, Covariance.law, hr, ht,
    div_div_div_cancel_right₀ (Covariance.norm_pos hp hn f 1).ne']

/-- Once the residual field is fixed, the remaining law is an exact
linear tilt of the residual Gibbs law. -/
theorem split_tilt {a b : I → ℝ} (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (hs : ∀ u i, b i * A u i = v * B u i) (x y : Field I) :
    tilt p A 1 (mix a b (x,y)) = tilt (tilt p A 1 (diag a x)) B v y := by
  apply twice hp hn
  intro u
  simp only [mix_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, diag_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_comm (b i), mul_assoc, hs u i]
    ring

theorem tilt_nonneg (hp : ∀ u, 0 ≤ p u) (A : U → I → ℝ) (x : Field I) (u : U) :
    0 ≤ tilt p A 1 x u := by
  unfold tilt Covariance.law Covariance.norm Covariance.ray
  exact div_nonneg (mul_nonneg (hp _) (exp_pos _).le)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (exp_pos _).le)

theorem tilt_total (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (A : U → I → ℝ) (x : Field I) : ∑ u, tilt p A 1 x u = 1 :=
  Covariance.law_total hp hn _ _

theorem pair_measurable (p : U → ℝ) (A : U → I → ℝ) (f : U × U → ℝ) :
    Measurable (fun x => pair (tilt p A 1 x) f) := by
  unfold pair tilt Covariance.mean Covariance.base Covariance.law Covariance.norm Covariance.ray
  fun_prop

private theorem pair_bound (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (A : U → I → ℝ) (f : U × U → ℝ) (x : Field I) :
    |pair (tilt p A 1 x) f| ≤ ∑ z, |f z| := by
  have h := Covariance.base_nonneg (tilt_nonneg hp A x) (tilt_nonneg hp A x)
  have ht := Covariance.base_total (tilt_total hp hn A x) (tilt_total hp hn A x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun z _ => by
    rw [abs_mul, abs_of_nonneg (h z)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum
      (fun w _ => h w) (Finset.mem_univ z)).trans_eq ht)

/-- Annealed expectation of a two-replica observable. Here c includes
the inverse temperature and x is a standard independent Gaussian vector. -/
def annealed (p : U → ℝ) (A : U → I → ℝ) (c : I → ℝ) (f : U × U → ℝ) : ℝ :=
  ∫ x, pair (tilt p A 1 (diag c x)) f ∂std I

/-- Extract any coordinatewise amplitude b no larger in absolute value
than c. The input Positive is applied only to the independent signal. -/
theorem extract (H : Positive) (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    {c b : I → ℝ} (hle : ∀ i, b i ^ 2 ≤ c i ^ 2)
    (hs : ∀ u i, b i * A u i = v * B u i)
    (hB : ∀ u, ∑ i, (B u i)^2 ≤ 1) (hv : 0 < v) :
    annealed p A c (negQ B) ≤ Scales.D v := by
  classical
  let a (i : I) := √(c i ^ 2 - b i ^ 2)
  have he (i : I) : c i ^ 2 = a i ^ 2 + b i ^ 2 := by
    rw [show a i = √(c i ^ 2 - b i ^ 2) from rfl,
      sq_sqrt (sub_nonneg.mpr (hle i)), sub_add_cancel]
  let F (z : Field I) := pair (tilt p A 1 z) (negQ B)
  have hm : Measurable F := pair_measurable p A (negQ B)
  have hi : Integrable (fun z => F (mix a b z)) ((std I).prod (std I)) :=
    .of_bound (hm.comp (mix a b).continuous.measurable).aestronglyMeasurable
      (∑ z, |negQ B z|) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact pair_bound hp hn A (negQ B) (mix a b z))
  change (∫ x, F (diag c x) ∂std I) ≤ _
  rw [← integral_map (diag c).continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    split_law he, integral_map (mix a b).continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hi]
  refine le_trans (integral_mono hi.integral_prod_left (integrable_const (Scales.D v)) ?_)
    (by simp)
  intro x
  simp only [F, split_tilt hp hn hs]
  exact H _ B (tilt_nonneg hp A (diag a x)) (tilt_total hp hn A (diag a x)) hB hv

/-- The disorder average of the two conditionally independent replicas
is one probability measure, valid simultaneously for every observable. -/
theorem replica_law [MeasurableSpace U] [MeasurableSingletonClass U]
    (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0) (A : U → I → ℝ) (c : I → ℝ) :
    ∃ ν : Measure (U × U), IsProbabilityMeasure ν ∧
      ∀ f : U × U → ℝ, (∫ z, f z ∂ν) = annealed p A c f := by
  let W (x : Field I) := tilt p A 1 (diag c x)
  let r (z : U × U) (x : Field I) := Covariance.base (W x) (W x) z
  have hr (z : U × U) (x : Field I) : 0 ≤ r z x :=
    Covariance.base_nonneg (tilt_nonneg hp A _) (tilt_nonneg hp A _) z
  have ht (x : Field I) : ∑ z, r z x = 1 :=
    Covariance.base_total (tilt_total hp hn A _) (tilt_total hp hn A _)
  have hi (z : U × U) : Integrable (r z) (std I) := by
    refine .of_bound ?_ 1 (ae_of_all _ fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold r W tilt Covariance.base Covariance.law Covariance.norm Covariance.ray
      fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (hr z x)]
      exact (Finset.single_le_sum (fun w _ => hr w x) (Finset.mem_univ z)).trans_eq (ht x)
  let m (z : U × U) := ∫ x, r z x ∂std I
  have hm (z : U × U) : 0 ≤ m z := integral_nonneg (hr z)
  have hm₁ : ∑ z, ENNReal.ofReal (m z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hm z)]
    unfold m
    rw [← integral_finsetSum _ (fun z _ => hi z)]
    simp [ht]
  let M := PMF.ofFintype (fun z => ENNReal.ofReal (m z)) hm₁
  refine ⟨M.toMeasure, inferInstance, ?_⟩
  intro f
  rw [M.integral_eq_sum]
  change _ = ∫ x, ∑ z, r z x * f z ∂std I
  rw [integral_finsetSum _ (fun z _ => (hi z).mul_const (f z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_mul_const, smul_eq_mul]
  exact congrArg (fun t => t * f z) (ENNReal.toReal_ofReal (hm z))

end

end GaussianFloor
