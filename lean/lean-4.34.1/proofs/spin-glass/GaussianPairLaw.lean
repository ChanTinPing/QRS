module

public import Covariance
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import GaussianMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
@[expose] public section

open MeasureTheory ProbabilityTheory GaussianMeasure Real
open scoped NNReal ENNReal

/-!
# Joint law of the two Gaussian fields

`law r` first samples the left field, then adds an independent residual
of variance `1 - r²` to `r` times this field. We identify this law with a
common Gaussian plus two independent residuals, including at both endpoints.
-/

namespace GaussianPairLaw

variable {I : Type*} [Fintype I]

abbrev Space (I : Type*) := I → ℝ
abbrev Pair (I : Type*) := Space I × Space I

noncomputable def noise (r : ℝ) : ℝ≥0 := (1 - r ^ 2).toNNReal

theorem noise_coe {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (noise r : ℝ) = 1 - r ^ 2 :=
  Real.coe_toNNReal _ (by nlinarith [hr.1, hr.2])

noncomputable def centered (v : ℝ≥0) : Measure (Space I) :=
  GaussianMeasure.product 0 v

instance centered_prob (v : ℝ≥0) : IsProbabilityMeasure (centered (I := I) v) := by
  unfold centered
  infer_instance

noncomputable def step (r : ℝ) : Pair I →L[ℝ] Pair I :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (r • ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)

omit [Fintype I] in
theorem step_apply (r : ℝ) (p : Pair I) : step r p = (p.1, r • p.1 + p.2) := rfl

noncomputable def law (r : ℝ) : Measure (Pair I) :=
  ((centered 1).prod (centered (noise r))).map (step r)

instance law_prob (r : ℝ) : IsProbabilityMeasure (law (I := I) r) := by
  refine ⟨?_⟩
  rw [law, Measure.map_apply (step r).continuous.measurable MeasurableSet.univ]
  simp

noncomputable def shared : (Space I × Pair I) →L[ℝ] Pair I :=
  let A := ContinuousLinearMap.fst ℝ (Space I) (Pair I)
  let B := ContinuousLinearMap.snd ℝ (Space I) (Pair I)
  (A + (ContinuousLinearMap.fst ℝ _ _).comp B).prod
    (A + (ContinuousLinearMap.snd ℝ _ _).comp B)

omit [Fintype I] in
theorem shared_apply (p : Space I × Pair I) :
    shared p = (p.1 + p.2.1, p.1 + p.2.2) := rfl

noncomputable def triple (r : ℝ) : Measure (Space I × Pair I) :=
  (centered r.toNNReal).prod
    ((centered (1 - r).toNNReal).prod (centered (1 - r).toNNReal))

instance triple_prob (r : ℝ) : IsProbabilityMeasure (triple (I := I) r) := by
  unfold triple
  infer_instance

private theorem scalar_cf (v : ℝ≥0) (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 v) L =
      Complex.exp (-(v : ℂ) * (L 1 : ℂ) ^ 2 / 2) := by
  have he : charFunDual (gaussianReal 0 v) L = charFun (gaussianReal 0 v) (L 1) := by
    rw [charFunDual_apply, charFun_apply_real]
    congr 1
    funext x
    have hx : L x = L 1 * x := by
      simpa [smul_eq_mul, mul_comm] using L.map_smul x (1 : ℝ)
    rw [hx, Complex.ofReal_mul]
  rw [he, charFun_gaussianReal]
  simp
  ring_nf

private theorem centered_cf [DecidableEq I] (v : ℝ≥0) (L : StrongDual ℝ (Space I)) :
    charFunDual (centered v) L =
      ∏ i, Complex.exp (-(v : ℂ) * (L (Pi.single i 1) : ℂ) ^ 2 / 2) := by
  unfold centered GaussianMeasure.product
  rw [charFunDual_pi]
  exact Finset.prod_congr rfl fun i _ => scalar_cf v _

/-- Common-noise representation, obtained by comparing characteristic
functions for every continuous linear functional on the pair of fields. -/
theorem shared_law {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (triple r).map (shared (I := I)) = law r := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  unfold triple law
  rw [charFunDual_map, charFunDual_map, charFunDual_prod, charFunDual_prod,
    charFunDual_prod]
  simp only [centered_cf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, shared_apply, step_apply, add_zero, zero_add, smul_zero,
    show (0 : Pair I).1 = 0 from rfl, show (0 : Pair I).2 = 0 from rfl, ← Complex.exp_add]
  have h1 : L (Pi.single i 1, Pi.single i 1) =
      L (Pi.single i 1, 0) + L (0, Pi.single i 1) := by rw [← map_add]; simp
  have h2 : L (Pi.single i 1, r • Pi.single i 1) =
      L (Pi.single i 1, 0) + r * L (0, Pi.single i 1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  rw [h1, h2]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
    Real.coe_toNNReal _ hr.1, Real.coe_toNNReal _ (sub_nonneg.mpr hr.2),
    noise_coe hr, Complex.ofReal_pow, Complex.ofReal_one, NNReal.coe_one]
  congr 1
  ring

/-- Exchangeability is immediate in the common-noise representation. -/
theorem swap_law {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (law (I := I) r).map Prod.swap = law r := by
  let flip := Prod.map (id : Space I → Space I) (Prod.swap : Pair I → Pair I)
  have hs : MeasurePreserving (Prod.swap : Pair I → Pair I)
      ((centered (1 - r).toNNReal).prod (centered (1 - r).toNNReal))
      ((centered (1 - r).toNNReal).prod (centered (1 - r).toNNReal)) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have hf : MeasurePreserving flip (triple r) (triple r) :=
    (MeasurePreserving.id (centered r.toNNReal)).prod hs
  rw [← shared_law hr, Measure.map_map measurable_swap shared.continuous.measurable]
  change (triple r).map (shared ∘ flip) = _
  rw [← Measure.map_map shared.continuous.measurable hf.measurable, hf.map_eq]

theorem fst_law (r : ℝ) : (law (I := I) r).map Prod.fst = centered 1 := by
  rw [law, Measure.map_map measurable_fst (step r).continuous.measurable]
  change ((centered 1).prod (centered (noise r))).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem snd_law {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (law (I := I) r).map Prod.snd = centered 1 := by
  have h := congrArg (fun μ : Measure (Pair I) => μ.map Prod.fst) (swap_law (I := I) hr)
  change (((law r).map Prod.swap : Measure (Pair I)).map Prod.fst) = _ at h
  rw [Measure.map_map measurable_fst measurable_swap] at h
  exact h.trans (fst_law r)

/-! ## Conditioning in either order -/

theorem translate (m : Space I) (v : ℝ≥0) :
    (centered v).map (MeasurableEquiv.addLeft m) = GaussianMeasure.product m v := by
  unfold centered GaussianMeasure.product
  let f := fun i (x : ℝ) => m i + x
  change (Measure.pi (fun _ : I => gaussianReal 0 v)).map (fun x i => f i (x i)) = _
  rw [Measure.pi_map_pi (f := f) (fun i => (measurable_const.add measurable_id).aemeasurable)]
  simp only [f, gaussianReal_map_const_add, zero_add]

noncomputable def conditional (r : ℝ) (x : Space I) : Measure (Space I) :=
  GaussianMeasure.product (r • x) (noise r)

theorem conditional_mean (r : ℝ) (x : Space I) (i : I) :
    (∫ y, y i ∂conditional r x) = r * x i := by
  have h := measurePreserving_eval (fun j => gaussianReal ((r • x) j) (noise r)) i
  have ht := integral_map (μ := Measure.pi fun j => gaussianReal ((r • x) j) (noise r))
    h.measurable.aemeasurable (f := fun y : ℝ => y)
    measurable_id.aestronglyMeasurable
  rw [h.map_eq, integral_id_gaussianReal] at ht
  exact ht.symm

/-- Left field standard, right field conditionally Gaussian. -/
theorem lintegral_right (r : ℝ) {f : Pair I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂law r) =
      ∫⁻ x, ∫⁻ y, f (x, y) ∂conditional r x ∂centered 1 := by
  rw [law, lintegral_map hf (step r).continuous.measurable,
    lintegral_prod (fun x => f (step r x)) (hf.comp (step r).continuous.measurable).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [conditional, ← translate, lintegral_map_equiv]
  rfl

/-- Right field standard, left field conditionally Gaussian. -/
theorem lintegral_left {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f : Pair I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂law r) =
      ∫⁻ y, ∫⁻ x, f (x, y) ∂conditional r y ∂centered 1 := by
  rw [← swap_law hr, lintegral_map hf measurable_swap]
  exact lintegral_right r (hf.comp measurable_swap)

theorem integral_right (r : ℝ) {f : Pair I → ℝ} (hf : Integrable f (law r)) :
    (∫ p, f p ∂law r) =
      ∫ x, ∫ y, f (x, y) ∂conditional r x ∂centered 1 := by
  have hm := (step (I := I) r).continuous.measurable.aemeasurable
    (μ := (centered 1).prod (centered (noise r)))
  rw [law, integral_map hm hf.aestronglyMeasurable,
    integral_prod (fun x => f (step r x)) ((integrable_map_measure hf.aestronglyMeasurable hm).mp hf)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [conditional, ← translate, integral_map_equiv]
  rfl

theorem integral_left {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f : Pair I → ℝ} (hf : Integrable f (law r)) :
    (∫ p, f p ∂law r) =
      ∫ y, ∫ x, f (x, y) ∂conditional r y ∂centered 1 := by
  have hs : MeasurePreserving (Prod.swap : Pair I → Pair I) (law r) (law r) :=
    ⟨measurable_swap, swap_law hr⟩
  have he := integral_map hs.measurable.aemeasurable (f := f)
    (by rw [hs.map_eq]; exact hf.aestronglyMeasurable)
  rw [hs.map_eq] at he
  exact he.trans (integral_right r (hs.integrable_comp_of_integrable hf))

theorem right_ae (r : ℝ) {f : Pair I → ℝ} (hf : Integrable f (law r)) :
    ∀ᵐ x ∂centered 1, Integrable (fun y => f (x, y)) (conditional r x) := by
  have hm := (step (I := I) r).continuous.measurable.aemeasurable
    (μ := (centered 1).prod (centered (noise r)))
  filter_upwards [((integrable_map_measure hf.aestronglyMeasurable hm).mp hf).prod_right_ae]
    with x hx
  rw [conditional, ← translate, (MeasurableEquiv.addLeft (r • x)).measurableEmbedding.integrable_map_iff]
  exact hx

theorem left_ae {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f : Pair I → ℝ} (hf : Integrable f (law r)) :
    ∀ᵐ y ∂centered 1, Integrable (fun x => f (x, y)) (conditional r y) := by
  have hs : MeasurePreserving (Prod.swap : Pair I → Pair I) (law r) (law r) :=
    ⟨measurable_swap, swap_law hr⟩
  have hsInt : Integrable (fun p : Pair I => f p.swap) (law r) :=
    hs.integrable_comp_of_integrable hf
  exact right_ae r (f := fun p : Pair I => f p.swap) hsInt

/-- Common noise gives a conditional square for a single scalar statistic. -/
theorem square {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (f : Space I → ℝ)
    (hi : Integrable (fun p => f p.1 * f p.2) (law r)) :
    (∫ p, f p.1 * f p.2 ∂law r) =
      ∫ z, (∫ y, f (z + y) ∂centered (1 - r).toNNReal) ^ 2 ∂centered r.toNNReal := by
  let F := fun p : Pair I => f p.1 * f p.2
  have hs : MeasurePreserving (shared (I := I)) (triple r) (law r) :=
    ⟨shared.continuous.measurable, shared_law hr⟩
  have he := integral_map hs.measurable.aemeasurable (f := F)
    (by rw [hs.map_eq]; exact hi.aestronglyMeasurable)
  rw [hs.map_eq] at he
  refine he.trans ?_
  have hi' := hs.integrable_comp_of_integrable hi
  unfold triple at hi' ⊢
  rw [integral_prod (fun p => F (shared p)) hi']
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [sq]
  exact integral_prod_mul (fun x => f (z + x)) (fun y => f (z + y))

/-- Initial slope sign for a sum of coordinates with the same observable
on the two fields. This is the sign after disorder averaging. -/
theorem initial_slope {J : Type*} [Fintype J] {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (f : J → Space I → ℝ)
    (hi : ∀ j, Integrable (fun p => f j p.1 * f j p.2) (law r)) :
    (∫ p, -(∑ j, f j p.1 * f j p.2) ∂law r) ≤ 0 := by
  rw [integral_neg, integral_finsetSum _ (fun j _ => hi j)]
  apply neg_nonpos.mpr
  refine Finset.sum_nonneg fun j _ => ?_
  rw [square hr (f j) (hi j)]
  exact integral_nonneg fun _ => sq_nonneg _

/-- A conditional upper bound for a nonnegative integrand yields a joint
bound and proves integrability. This works for the shifted exponential. -/
theorem bound_right (r : ℝ) {f : Pair I → ℝ} {C : ℝ} (hm : Measurable f)
    (hn : ∀ p, 0 ≤ f p) (hi : ∀ x, Integrable (fun y => f (x, y)) (conditional r x))
    (hb : ∀ x, (∫ y, f (x, y) ∂conditional r x) ≤ C) :
    Integrable f (law r) ∧ (∫ p, f p ∂law r) ≤ C := by
  have htest (x : Space I) :
      (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂conditional r x) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ fun y => hn (x, y))]
    exact ENNReal.ofReal_le_ofReal (hb x)
  have hjoint : (∫⁻ p, ENNReal.ofReal (f p) ∂law r) ≤ ENNReal.ofReal C := by
    rw [lintegral_right r hm.ennreal_ofReal]
    have ht := lintegral_mono (μ := centered 1) htest
    simpa using ht
  have hint : Integrable f (law r) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr
      (hjoint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hc : 0 ≤ C := (integral_nonneg (fun y => hn (0, y)) (μ := conditional r 0)).trans (hb 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hn)] at hjoint
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hc).mp hjoint⟩

theorem bound_left {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f : Pair I → ℝ} {C : ℝ} (hm : Measurable f)
    (hn : ∀ p, 0 ≤ f p) (hi : ∀ y, Integrable (fun x => f (x, y)) (conditional r y))
    (hb : ∀ y, (∫ x, f (x, y) ∂conditional r y) ≤ C) :
    Integrable f (law r) ∧ (∫ p, f p ∂law r) ≤ C := by
  have hs : MeasurePreserving (Prod.swap : Pair I → Pair I) (law r) (law r) :=
    ⟨measurable_swap, swap_law hr⟩
  have h := bound_right r (hm.comp measurable_swap) (fun p => hn p.swap) hi hb
  have hint := (hs.integrable_comp hm.aestronglyMeasurable).mp h.1
  have he := integral_map (μ := law r) hs.measurable.aemeasurable (f := f)
    hm.aestronglyMeasurable
  rw [hs.map_eq] at he
  exact ⟨hint, he.trans_le h.2⟩

/-- Residual integration by parts in the second field. The three
integrability hypotheses are on the actual joint law. -/
theorem ibp_right [DecidableEq I] (r : ℝ) (i : I) (f g : Pair I → ℝ)
    (hd : ∀ x y t, HasDerivAt (fun s => f (x, Function.update y i s))
      (g (x, Function.update y i t)) t)
    (hf : Integrable f (law r)) (hg : Integrable g (law r))
    (hz : Integrable (fun p => (p.2 i - r * p.1 i) * f p) (law r)) :
    (∫ p, (p.2 i - r * p.1 i) * f p ∂law r) = (noise r : ℝ) * ∫ p, g p ∂law r := by
  rw [integral_right r hz, integral_right r hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [right_ae r hf, right_ae r hg, right_ae r hz] with x hfx hgx hzx
  exact stein_product (r • x) (noise r) i _ _ (hd x) hfx hgx hzx

theorem ibp_left [DecidableEq I] {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (i : I) (f g : Pair I → ℝ)
    (hd : ∀ y x t, HasDerivAt (fun s => f (Function.update x i s, y))
      (g (Function.update x i t, y)) t)
    (hf : Integrable f (law r)) (hg : Integrable g (law r))
    (hz : Integrable (fun p => (p.1 i - r * p.2 i) * f p) (law r)) :
    (∫ p, (p.1 i - r * p.2 i) * f p ∂law r) = (1 - r ^ 2) * ∫ p, g p ∂law r := by
  rw [integral_left hr hz, integral_left hr hg, ← integral_const_mul, ← noise_coe hr]
  apply integral_congr_ae
  filter_upwards [left_ae hr hf, left_ae hr hg, left_ae hr hz] with y hfy hgy hzy
  exact stein_product (r • y) (noise r) i _ _ (hd y) hfy hgy hzy

/-! ## The two fixed-field laws at zero interaction -/

variable {U : Type*} [Fintype U]

/-- Nonpositivity of the expected zero derivative. The common prior can
be any measurable assignment of probabilities to the field. -/
theorem expected_slope {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (p : Space I → U → ℝ) (hm : ∀ u, Measurable fun x => p x u)
    (hp : ∀ x u, 0 ≤ p x u) (ht : ∀ x, ∑ u, p x u = 1)
    (A : U → I → ℝ) (q : U → U → ℝ) (hq : ∀ u v, q u v = ∑ i, A u i * A v i) :
    (∫ z, deriv (Covariance.free (p z.1) (p z.2) q) 0 ∂law r) ≤ 0 := by
  let f := fun i (x : Space I) => Covariance.mean (p x) (fun u => A u i)
  have hf (i : I) : Measurable (f i) := by
    unfold f Covariance.mean
    fun_prop
  have hb (i : I) (x : Space I) : |f i x| ≤ ∑ u, |A u i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun u _ => ?_
    have hu : p x u ≤ 1 :=
      (Finset.single_le_sum (f := p x) (fun v _ => hp x v) (Finset.mem_univ u)).trans_eq (ht x)
    rw [abs_mul, abs_of_nonneg (hp x u)]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  have hi (i : I) : Integrable (fun z : Pair I => f i z.1 * f i z.2) (law r) := by
    refine .of_bound (((hf i).comp measurable_fst).mul
      ((hf i).comp measurable_snd)).aestronglyMeasurable ((∑ u, |A u i|) ^ 2)
      (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hb i _) (hb i _) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  simp_rw [fun x y => Covariance.slope_zero (hp x) (ht x) (hp y) (ht y) A A q hq]
  exact initial_slope hr f hi

/-! ## Differentiation under the disorder expectation -/

noncomputable def free (p : Space I → U → ℝ) (q : U → U → ℝ) (a r : ℝ) : ℝ :=
  ∫ z, Covariance.free (p z.1) (p z.2) q a ∂law r

noncomputable def slope (p : Space I → U → ℝ) (q : U → U → ℝ) (a : ℝ) (z : Pair I) : ℝ :=
  Covariance.mean (Covariance.thermal (p z.1) (p z.2) q a) (fun x => -Covariance.overlap q x)

noncomputable def curvature (p : Space I → U → ℝ) (q : U → U → ℝ) (a : ℝ)
    (z : Pair I) : ℝ :=
  Covariance.cov (Covariance.thermal (p z.1) (p z.2) q a) (Covariance.overlap q)
    (Covariance.overlap q)

variable (p : Space I → U → ℝ) (hm : ∀ u, Measurable fun x => p x u)
    (hp : ∀ x u, 0 ≤ p x u) (ht : ∀ x, ∑ u, p x u = 1)
    (q : U → U → ℝ) (hb : ∀ u v, |q u v| ≤ 1)

section Pointwise
omit [Fintype I]

include hp ht in
theorem free_diff_point (a : ℝ) (z : Pair I) :
    HasDerivAt (Covariance.free (p z.1) (p z.2) q) (slope p q a z) a := by
  rw [Covariance.free_eq]
  exact Covariance.log_diff (Covariance.base_nonneg (hp z.1) (hp z.2))
    (by rw [Covariance.base_total (ht z.1) (ht z.2)]; exact one_ne_zero) _ _

include hp ht in
theorem slope_diff_point (a : ℝ) (z : Pair I) :
    HasDerivAt (fun t => slope p q t z) (curvature p q a z) a := by
  have hn : ∑ x, Covariance.base (p z.1) (p z.2) x ≠ 0 := by
    rw [Covariance.base_total (ht z.1) (ht z.2)]; exact one_ne_zero
  refine (Covariance.mean_diff (Covariance.base_nonneg (hp z.1) (hp z.2)) hn
    (fun x => -Covariance.overlap q x) (fun x => -Covariance.overlap q x) a).congr_deriv ?_
  simp only [curvature, Covariance.thermal, Covariance.cov, Covariance.mean, neg_mul,
    mul_neg, neg_neg, Finset.sum_neg_distrib]

include hp ht in
theorem mean_bound (a : ℝ) (z : Pair I) (g : U × U → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |Covariance.mean (Covariance.thermal (p z.1) (p z.2) q a) g| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (Covariance.thermal_total (hp z.1) (ht z.1) (hp z.2) (ht z.2) q a).le
  refine Finset.sum_le_sum fun x _ => ?_
  have h := Covariance.thermal_nonneg (hp z.1) (hp z.2) q a x
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_of_le_one_right h (hg x)

include hp ht hb in
theorem slope_bound (a : ℝ) (z : Pair I) : |slope p q a z| ≤ 1 := by
  refine mean_bound p hp ht q a z _ (fun x => ?_)
  rw [abs_neg]
  exact hb x.1 x.2

include hp ht hb in
theorem curvature_bound (a : ℝ) (z : Pair I) : |curvature p q a z| ≤ 2 := by
  have h1 := mean_bound p hp ht q a z (Covariance.overlap q) (fun x => hb x.1 x.2)
  have h2 := mean_bound p hp ht q a z (fun x => Covariance.overlap q x * Covariance.overlap q x)
    (fun x => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hb x.1 x.2)).trans (hb x.1 x.2))
  unfold curvature Covariance.cov
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [(mul_le_of_le_one_right (abs_nonneg _) h1).trans h1]

include hm in
theorem measurable_slope (a : ℝ) : Measurable (slope p q a) := by
  unfold slope Covariance.mean Covariance.thermal Covariance.law Covariance.norm Covariance.ray
    Covariance.base
  fun_prop

include hm in
theorem measurable_curvature (a : ℝ) : Measurable (curvature p q a) := by
  unfold curvature Covariance.cov Covariance.mean Covariance.thermal Covariance.law
    Covariance.norm Covariance.ray Covariance.base
  fun_prop

include hp ht hb in
theorem bound_point (a : ℝ) (z : Pair I) :
    |Covariance.free (p z.1) (p z.2) q a| ≤ |a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact Covariance.free_bound (hp z.1) (ht z.1) (hp z.2) (ht z.2) q hb ha
  · rw [abs_of_nonpos ha]
    have h := Covariance.free_bound (hp z.1) (ht z.1) (hp z.2) (ht z.2)
      (fun u v => -q u v) (fun u v => by simpa only [abs_neg] using hb u v) (neg_nonneg.mpr ha)
    simpa only [Covariance.free, neg_neg, mul_neg, neg_mul] using h

end Pointwise

include hm hp ht hb in
theorem free_diff (a r : ℝ) :
    HasDerivAt (fun t => free p q t r) (∫ z, slope p q a z ∂law r) a := by
  let F := fun (t : ℝ) (z : Pair I) => Covariance.free (p z.1) (p z.2) q t
  have hf (t : ℝ) : Measurable (F t) := by
    unfold F Covariance.free
    fun_prop
  have hi : Integrable (F a) (law r) :=
    .of_bound (hf a).aestronglyMeasurable |a| (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact bound_point p hp ht q hb a z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := slope p q)
    (x₀ := a) (s := Set.univ) (bound := fun _ => (1 : ℝ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hf t).aestronglyMeasurable) hi
    (measurable_slope p hm q a).aestronglyMeasurable
    (ae_of_all _ fun z t _ => by rw [Real.norm_eq_abs]; exact slope_bound p hp ht q hb t z)
    (integrable_const _) (ae_of_all _ fun z t _ => free_diff_point p hp ht q t z)).2

include hm hp ht hb in
theorem second_diff (a r : ℝ) :
    HasDerivAt (deriv (fun t => free p q t r)) (∫ z, curvature p q a z ∂law r) a := by
  rw [show deriv (fun t => free p q t r) = fun t => ∫ z, slope p q t z ∂law r from
    funext fun t => (free_diff p hm hp ht q hb t r).deriv]
  have hi : Integrable (slope p q a) (law r) :=
    .of_bound (measurable_slope p hm q a).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact slope_bound p hp ht q hb a z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := slope p q)
    (F' := curvature p q) (x₀ := a) (s := Set.univ) (bound := fun _ => (2 : ℝ))
    Filter.univ_mem (Filter.Eventually.of_forall fun t => (measurable_slope p hm q t).aestronglyMeasurable)
    hi (measurable_curvature p hm q a).aestronglyMeasurable
    (ae_of_all _ fun z t _ => by rw [Real.norm_eq_abs]; exact curvature_bound p hp ht q hb t z)
    (integrable_const _) (ae_of_all _ fun z t _ => slope_diff_point p hp ht q t z)).2

include hm hp ht hb in
theorem zero_slope {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (A : U → I → ℝ) (hq : ∀ u v, q u v = ∑ i, A u i * A v i) :
    deriv (fun t => free p q t r) 0 ≤ 0 := by
  rw [(free_diff p hm hp ht q hb 0 r).deriv]
  have h := expected_slope hr p hm hp ht A q hq
  simp_rw [fun z : Pair I => (free_diff_point p hp ht q 0 z).deriv] at h
  exact h

/-! ## Parameterization by a fixed standard product -/

noncomputable def param (r : ℝ) (z : Pair I) : Pair I :=
  (z.1, r • z.1 + √(1 - r ^ 2) • z.2)

/-- The two independent inputs have a law independent of the parameter. -/
theorem param_law (r : ℝ) :
    MeasurePreserving (param (I := I) r) ((centered 1).prod (centered 1)) (law r) := by
  let s := √(1 - r ^ 2)
  have hs : MeasurePreserving (fun z : Space I => s • z) (centered 1) (centered (noise r)) := by
    refine ⟨by fun_prop, ?_⟩
    let f := fun (_ : I) (x : ℝ) => s * x
    have he : NNReal.mk (s ^ 2) (sq_nonneg s) = noise r := by
      apply NNReal.eq
      exact Real.sq_sqrt'
    change (Measure.pi (fun _ : I => gaussianReal 0 1)).map (fun z i => f i (z i)) =
      Measure.pi (fun _ => gaussianReal 0 (noise r))
    rw [Measure.pi_map_pi (f := f) (fun i => (measurable_const.mul measurable_id).aemeasurable)]
    simp only [f, gaussianReal_map_const_mul, mul_zero, he, mul_one]
  have hstep : MeasurePreserving (step (I := I) r) ((centered 1).prod (centered (noise r)))
      (law r) := ⟨(step r).continuous.measurable, rfl⟩
  exact hstep.comp ((MeasurePreserving.id (centered (I := I) 1)).prod hs)

theorem integral_param (r : ℝ) {f : Pair I → ℝ} (hm : Measurable f) :
    (∫ z, f z ∂law r) =
      ∫ z, f (param r z) ∂(centered 1).prod (centered 1) := by
  have h := param_law (I := I) r
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]

/-- Bounded continuous observables have continuous expectations, even at
the perfectly correlated endpoint. -/
theorem continuous_law {f : Pair I → ℝ} (hc : Continuous f) {K : ℝ} (h : ∀ z, |f z| ≤ K) :
    Continuous (fun r => ∫ z, f z ∂law r) := by
  simp_rw [fun r => integral_param r hc.measurable]
  refine continuous_of_dominated (F := fun r z => f (param r z)) (bound := fun _ => K)
    (fun r => (hc.measurable.comp (param_law r).measurable).aestronglyMeasurable)
    (fun r => ae_of_all _ fun z => ?_) (integrable_const _) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs]; exact h _
  · unfold param
    fun_prop

include hp ht hb in
theorem free_continuous (hc : ∀ u, Continuous fun x => p x u) (a : ℝ) :
    Continuous (free p q a) := by
  refine continuous_law (K := |a|) ?_ (bound_point p hp ht q hb a)
  unfold Covariance.free
  exact Continuous.log (by fun_prop) (fun z =>
    (GaussianShift.pair_partition_pos (hp z.1) (ht z.1) (hp z.2) (ht z.2) q a).ne')

include hm hp ht hb in
theorem free_bound (a r : ℝ) :
    |free p q a r| ≤ |a| := by
  let F := fun z : Pair I => Covariance.free (p z.1) (p z.2) q a
  have hm : Measurable F := by unfold F Covariance.free; fun_prop
  have hi : Integrable F (law r) := .of_bound hm.aestronglyMeasurable |a|
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact bound_point p hp ht q hb a z)
  have he := integral_mono hi.abs (integrable_const |a|) (bound_point p hp ht q hb a)
  have hle := abs_integral_le_integral_abs.trans he
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact hle

/-! ## Exponential moment in the joint law -/

/-- Integrate the finite-label shift estimate over the other standard
field. The second field enters via any measurable family of log weights.
The statement covers the opposite term too after exchanging the labels. -/
theorem joint_moment {J : Type*} [Fintype J]
    {P : U → ℝ} {W : J → ℝ} (hP : ∀ u, 0 ≤ P u) (hP₁ : ∑ u, P u = 1)
    (hW : ∀ j, 0 ≤ W j) (hW₁ : ∑ j, W j = 1)
    (A : U → I → ℝ) (t : J → I → ℝ) (offset : U → ℝ)
    (Y : Space I → J → ℝ) (hY : ∀ j, Measurable fun y => Y y j)
    (Q : U → J → ℝ) (hq : ∀ u j, Q u j = ∑ i, t j i * A u i)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hv : ∀ j, (∑ i, t j i ^ 2) ≤ 1)
    {lam a : ℝ} (hl : 0 < lam) (ha : 0 ≤ a) (hal : a ≤ lam / 2) :
    let H := fun z : Pair I =>
      ∑ j, exp (∑ i, t j i * (z.1 i - r * z.2 i)) *
        GaussianMeasure.marginal P W A offset (Y z.2) Q lam a j z.1
    Integrable H (law r) ∧ (∫ z, H z ∂law r) ≤ √(exp 1) := by
  intro H
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
  have he := noise_coe hr'
  have hlow : 3 / 4 ≤ (noise r : ℝ) := by nlinarith [hr.1, hr.2]
  have hn : noise r ≠ 0 := by
    have : 0 < (noise r : ℝ) := by linarith
    exact_mod_cast this.ne'
  have hak : a < lam * noise r := by nlinarith [mul_le_mul_of_nonneg_left hlow hl.le]
  have ht' (j : J) : ∑ i, (noise r : ℝ) * t j i ^ 2 / 2 ≤ 1 / 2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    have hi := mul_le_mul_of_nonneg_left (hv j) (show (0:ℝ) ≤ noise r from NNReal.zero_le_coe)
    nlinarith [sq_nonneg r]
  have hc (y : Space I) := GaussianMeasure.pair_moment hP hP₁ hW hW₁ (r • y)
    A t offset (Y y) Q hq hn ht' ha hak
  refine bound_left hr' (f := H) ?_ ?_ (fun y => (hc y).1) (fun y => (hc y).2)
  · unfold H GaussianMeasure.marginal GaussianMeasure.total GaussianShift.mass GaussianMeasure.field
    fun_prop
  · intro z
    have hb' (j : J) : 0 ≤ GaussianMeasure.total P W A offset (Y z.2) Q lam a j z.1 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hP _) (hW _)) (exp_pos _).le
    exact Finset.sum_nonneg fun j _ => mul_nonneg (exp_pos _).le
      (div_nonneg (hb' j) (Finset.sum_nonneg fun k _ => hb' k))

end GaussianPairLaw
