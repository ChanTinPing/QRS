module

public import GaussianShift
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-!
# Gaussian translation and integration by parts

Here `v` denotes a variance, not a standard deviation. All statements
allow an arbitrary fixed mean, for instance the conditional mean `r Y`.
Extended nonnegative integrals are used for unbounded translation tests.
-/

namespace GaussianMeasure

variable {I : Type*} [Fintype I]

noncomputable def product (m : I → ℝ) (v : ℝ≥0) : Measure (I → ℝ) :=
  Measure.pi (fun i => gaussianReal (m i) v)

noncomputable def density (m : I → ℝ) (v : ℝ≥0) (x : I → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (m i) v (x i)

theorem density_nonneg (m : I → ℝ) (v : ℝ≥0) (x : I → ℝ) : 0 ≤ density m v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem density_measurable (m : I → ℝ) (v : ℝ≥0) : Measurable (density m v) := by
  unfold density
  fun_prop

/-- Density of the independent finite product relative to Lebesgue measure. -/
theorem product_eq (m : I → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    product m v = volume.withDensity (fun x => ENNReal.ofReal (density m v x)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (density m v x) ∂(Measure.pi (fun _ : I => (volume : Measure ℝ))).restrict
    (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi : Integrable (density m v) (Measure.pi (fun i => volume.restrict (s i))) :=
    Integrable.fintype_prod fun i => (integrable_gaussianPDFReal (m i) v).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg m v))]
  unfold density
  rw [integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (m i) v)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg (m i) v))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral (m i) hv (s i)).symm

/-- Completion of the square for a single coordinate. -/
theorem pdf_shift (m x t : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPDFReal m v x * exp (t * (x - m)) =
      exp (v * t ^ 2 / 2) * gaussianPDFReal m v (x - v * t) := by
  have h : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  unfold gaussianPDFReal
  rw [mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
  congr 2
  field_simp
  ring

/-- Vector form with independent coordinates, common variance and arbitrary mean. -/
theorem density_shift (m x t : I → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    density m v x * exp (∑ i, t i * (x i - m i)) =
      exp (∑ i, v * t i ^ 2 / 2) * density m v (x - fun i => v * t i) := by
  unfold density
  rw [exp_sum, exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pdf_shift (m i) (x i) (t i) hv

/-- Gaussian translation for every measurable nonnegative test, including
tests with infinite integral. In the conditional application fix `Y`, take
`m = r Y`, `v = 1 - r²` and let the shift direction depend on the fixed label. -/
theorem shift (m t : I → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (f : (I → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (exp (∑ i, t i * (x i - m i))) * f x ∂product m v) =
      ENNReal.ofReal (exp (∑ i, v * t i ^ 2 / 2)) *
        ∫⁻ x, f (x + fun i => v * t i) ∂product m v := by
  have hd := (density_measurable m v).ennreal_ofReal
  have hm : Measurable (fun x : I → ℝ =>
      ENNReal.ofReal (exp (∑ i, t i * (x i - m i))) * f x) := by fun_prop
  let b : I → ℝ := fun i => v * t i
  have ht : Measurable (fun x => f (x + b)) := by fun_prop
  rw [product_eq m hv, lintegral_withDensity_eq_lintegral_mul volume hd hm,
    lintegral_withDensity_eq_lintegral_mul volume hd ht,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_add_right_eq_self (μ := volume) _ b]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (density_nonneg _ _ _),
    ← ENNReal.ofReal_mul (exp_pos _).le]
  rw [density_shift m (x + b) t hv]
  change ENNReal.ofReal (exp _ * density m v (x + b - b)) * _ = _
  rw [add_sub_cancel_right]

instance probability (m : I → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (product m v) := by
  unfold product
  infer_instance

/-- Real-valued nonnegative version. Integrability on the translated side
is sufficient. The weighted integral on the left is proved finite. -/
theorem shift_nonneg (m t : I → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (f : (I → ℝ) → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => f (x + fun i => v * t i)) (product m v)) :
    Integrable (fun x => exp (∑ i, t i * (x i - m i)) * f x) (product m v) ∧
    (∫ x, exp (∑ i, t i * (x i - m i)) * f x ∂product m v) =
      exp (∑ i, v * t i ^ 2 / 2) * ∫ x, f (x + fun i => v * t i) ∂product m v := by
  let L := fun x : I → ℝ => exp (∑ i, t i * (x i - m i)) * f x
  let c := exp (∑ i, v * t i ^ 2 / 2)
  have hm : Measurable L := by unfold L; fun_prop
  have hl : ∀ x, 0 ≤ L x := fun x => mul_nonneg (exp_pos _).le (hn x)
  have h : (∫⁻ x, ENNReal.ofReal (L x) ∂product m v) =
      ENNReal.ofReal c * ENNReal.ofReal (∫ x, f (x + fun i => v * t i) ∂product m v) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => hn _)]
    simp only [L, ENNReal.ofReal_mul (exp_pos _).le]
    exact shift m t hv _ hf.ennreal_ofReal
  have hint : Integrable L (product m v) := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hl)).mpr ?_⟩
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hl),
    ← ENNReal.ofReal_mul (show 0 ≤ c from (exp_pos _).le)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hl)
    (mul_nonneg (exp_pos _).le (integral_nonneg (fun _ => hn _)))).mp h

/-- The exponential moment bound for the first shift in `eq:translate`, conditionally
on the other field. The marginal `R j x` can depend on the entire field.
The pointwise input `hr` is exactly the shifted mass bound in `eq:shift`. -/
theorem moment_bound {J : Type*} [Fintype J]
    (m : I → ℝ) (t : J → I → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (R : J → (I → ℝ) → ℝ) (hm : ∀ j, Measurable (R j)) (hn : ∀ j x, 0 ≤ R j x)
    (hr : ∀ x, (∑ j, R j (x + fun i => v * t j i)) ≤ 1)
    (ht : ∀ j, (∑ i, v * t j i ^ 2 / 2) ≤ 1 / 2) :
    Integrable (fun x => ∑ j, exp (∑ i, t j i * (x i - m i)) * R j x) (product m v) ∧
    (∫ x, ∑ j, exp (∑ i, t j i * (x i - m i)) * R j x ∂product m v) ≤ √(exp 1) := by
  let A := fun j (x : I → ℝ) => R j (x + fun i => v * t j i)
  have ha : ∀ j x, 0 ≤ A j x := fun j x => hn j _
  have hi (j : J) : Integrable (A j) (product m v) := by
    have hmeas : Measurable (A j) := (hm j).comp (by fun_prop)
    refine .of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha j x)]
    exact (Finset.single_le_sum (f := fun k => A k x) (fun k _ => ha k x)
      (Finset.mem_univ j)).trans (hr x)
  have hs j := shift_nonneg m (t j) hv (R j) (hm j) (hn j) (hi j)
  have htot : (∫ x, ∑ j, A j x ∂product m v) ≤ 1 := by
    have hb := integral_mono (integrable_finsetSum _ (fun j _ => hi j)) (integrable_const (1 : ℝ)) hr
    simpa using hb
  rw [integral_finsetSum _ (fun j _ => hi j)] at htot
  refine ⟨integrable_finsetSum _ (fun j _ => (hs j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hs j).1)]
  calc
    _ ≤ ∑ j, √(exp 1) * ∫ x, A j x ∂product m v := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [(hs j).2, ← exp_half]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ht j)) (integral_nonneg (ha j))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left htot (sqrt_nonneg (exp 1))

/-! ## The conditional tilted pair -/

variable {U J : Type*} [Fintype U] [Fintype J]

/-- `X` is the variable first field. A fixed offset may be included. -/
noncomputable def field (A : U → I → ℝ) (offset : U → ℝ) (X : I → ℝ) (u : U) : ℝ :=
  offset u + ∑ i, X i * A u i

/-- Unnormalized second marginal at a common first field. -/
noncomputable def total (p : U → ℝ) (w : J → ℝ) (A : U → I → ℝ)
    (offset : U → ℝ) (Y : J → ℝ) (q : U → J → ℝ) (lam a : ℝ)
    (j : J) (X : I → ℝ) : ℝ :=
  GaussianShift.mass p (field A offset X) w Y q lam 0 a j j

noncomputable def marginal (p : U → ℝ) (w : J → ℝ) (A : U → I → ℝ)
    (offset : U → ℝ) (Y : J → ℝ) (q : U → J → ℝ) (lam a : ℝ)
    (j : J) (X : I → ℝ) : ℝ :=
  total p w A offset Y q lam a j X / ∑ z, total p w A offset Y q lam a z X

omit [Fintype J] in
theorem total_shift (p : U → ℝ) (w : J → ℝ) (A : U → I → ℝ) (t : J → I → ℝ)
    (offset : U → ℝ) (Y : J → ℝ) (q : U → J → ℝ)
    (hq : ∀ u j, q u j = ∑ i, t j i * A u i) (lam a : ℝ) (v : ℝ≥0)
    (X : I → ℝ) (j z : J) :
    total p w A offset Y q lam a z (X + fun i => v * t j i) =
      GaussianShift.mass p (field A offset X) w Y q lam (lam * v) a j z := by
  unfold total GaussianShift.mass
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : field A offset (X + fun i => v * t j i) u =
      field A offset X u + v * q u j := by
    simp only [field, hq, Pi.add_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.mul_sum, add_assoc]
  rw [he]
  congr 2
  ring

/-- The exponential moment in `eq:translate`, at every fixed second field, for the
actual finite tilted joint prior. No bound on the first label vectors is
needed. The condition on the second vectors follows from unit norm and
`v ≤ 1`. Apply the result with interchanged labels for the other term. -/
theorem pair_moment {p : U → ℝ} {w : J → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (m : I → ℝ) (A : U → I → ℝ) (t : J → I → ℝ)
    (offset : U → ℝ) (Y : J → ℝ) (q : U → J → ℝ)
    (hq : ∀ u j, q u j = ∑ i, t j i * A u i)
    {v : ℝ≥0} (hv : v ≠ 0) (ht : ∀ j, (∑ i, v * t j i ^ 2 / 2) ≤ 1 / 2)
    {lam a : ℝ} (ha : 0 ≤ a) (hak : a < lam * v) :
    let R := marginal p w A offset Y q lam a
    Integrable (fun x => ∑ j, exp (∑ i, t j i * (x i - m i)) * R j x) (product m v) ∧
    (∫ x, ∑ j, exp (∑ i, t j i * (x i - m i)) * R j x ∂product m v) ≤ √(exp 1) := by
  intro R
  have hmeas (j : J) : Measurable (R j) := by
    unfold R marginal total GaussianShift.mass field
    fun_prop
  have hpos (j : J) (x : I → ℝ) : 0 ≤ total p w A offset Y q lam a j x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hp _) (hw _)) (exp_pos _).le
  have hn (j : J) (x : I → ℝ) : 0 ≤ R j x :=
    div_nonneg (hpos j x) (Finset.sum_nonneg fun z _ => hpos z x)
  refine moment_bound m t hv R hmeas hn (fun x => ?_) ht
  unfold R marginal
  simp_rw [total_shift p w A t offset Y q hq lam a v x]
  exact GaussianShift.gaussian_shift hp hp₁ hw hw₁ (field A offset x) Y q lam ha hak

/-! ## One-dimensional Stein identity -/

theorem pdf_deriv (m x : ℝ) (v : ℝ≥0) :
    HasDerivAt (gaussianPDFReal m v)
      (-(v : ℝ)⁻¹ * (gaussianPDFReal m v x * (x - m))) x := by
  unfold gaussianPDFReal
  have hd := ((((hasDerivAt_id' x).sub_const m).fun_pow 2).neg.div_const
    (2 * (v : ℝ))).exp
  refine (hd.const_mul _).congr_deriv ?_
  simp only [Pi.neg_apply]
  norm_num
  ring

theorem integrable_pdf_mul {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal m v)) :
    Integrable (fun x => gaussianPDFReal m v x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv] at hf
  have hi := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF m v)
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mp hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hi

/-- Stein identity with direct integrability assumptions. There is no
unproved assertion that the product vanishes at infinity. -/
theorem stein (m : ℝ) (v : ℝ≥0) (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : Integrable f (gaussianReal m v)) (hg : Integrable g (gaussianReal m v))
    (hxf : Integrable (fun x => (x - m) * f x) (gaussianReal m v)) :
    (∫ x, (x - m) * f x ∂gaussianReal m v) = v * ∫ x, g x ∂gaussianReal m v := by
  by_cases hv : v = 0
  · simp [hv]
  have h : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  let d := gaussianPDFReal m v
  let d' := fun x => -(v : ℝ)⁻¹ * (d x * (x - m))
  have hi : Integrable (d' * f) := by
    have hx := (integrable_pdf_mul hv hxf).const_mul (-(v : ℝ)⁻¹)
    simpa only [d', d, Pi.mul_def, mul_assoc] using hx
  have hpart := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := d) (u' := d') (v := f) (v' := g)
    (fun x _ => pdf_deriv m x v) (fun x _ => hd x)
    (integrable_pdf_mul hv hg) hi (integrable_pdf_mul hv hf)
  have he : (∫ x, d' x * f x) = -(v : ℝ)⁻¹ * ∫ x, d x * ((x - m) * f x) := by
    simp only [d', mul_assoc, integral_const_mul]
  rw [he] at hpart
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  change (∫ x, d x * ((x - m) * f x)) = (v : ℝ) * ∫ x, d x * g x
  rw [hpart]
  field_simp

/-- Every bounded differentiable test with bounded derivative. -/
theorem stein_bounded (m : ℝ) (v : ℝ≥0) (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    {C D : ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ D) :
    (∫ x, (x - m) * f x ∂gaussianReal m v) = v * ∫ x, g x ∂gaussianReal m v := by
  have hm : Measurable f := (continuous_iff_continuousAt.mpr
    (fun x => (hd x).continuousAt)).measurable
  have hm' : Measurable g := by
    rw [show g = deriv f from funext fun x => (hd x).deriv.symm]
    exact measurable_deriv f
  have hid : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  have hfc : ∀ x, ‖f x‖ ≤ C := fun x => by simpa only [Real.norm_eq_abs] using hf x
  have hgc : ∀ x, ‖g x‖ ≤ D := fun x => by simpa only [Real.norm_eq_abs] using hg x
  exact stein m v f g hd
    (.of_bound hm.aestronglyMeasurable C (ae_of_all _ hfc))
    (.of_bound hm'.aestronglyMeasurable D (ae_of_all _ hgc))
    ((hid.sub (integrable_const m)).mul_bdd hm.aestronglyMeasurable (ae_of_all _ hfc))

/-! ## Independent finite product -/

variable [DecidableEq I]

/-- Resampling one coordinate preserves any independent product law. -/
theorem resample (μ : I → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : I) :
    MeasurePreserving (fun p : (I → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  have he : (fun p : (I → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨h, h'⟩ j
      by_cases hj : j = i
      · simpa [hj] using h'
      · simpa [hj] using h j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    Measure.pi_pi]
  have ht := Finset.mem_univ i
  rw [← Finset.prod_erase_mul _ (fun j => μ j (Function.update s i Set.univ j)) ht]
  simp only [Function.update_self, measure_univ, mul_one]
  refine Eq.trans ?_ (Finset.prod_erase_mul _ (fun j => μ j (s j)) ht)
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

/-- Integrate along the chosen coordinate first, keeping the others fixed. -/
theorem integral_resample (μ : I → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : I)
    {f : (I → ℝ) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ x, ∫ t, f (Function.update x i t) ∂μ i ∂Measure.pi μ := by
  have hm := resample μ i
  have he := integral_map hm.measurable.aemeasurable
    (f := f) (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.trans (integral_prod _ (hm.integrable_comp_of_integrable hf))

/-- Stein identity in coordinate `i`. Only that derivative is required.
The three integrability assumptions imply their counterparts on almost
every slice by Fubini. -/
theorem stein_product (m : I → ℝ) (v : ℝ≥0) (i : I) (f g : (I → ℝ) → ℝ)
    (hd : ∀ x t, HasDerivAt (fun y => f (Function.update x i y)) (g (Function.update x i t)) t)
    (hf : Integrable f (product m v)) (hg : Integrable g (product m v))
    (hxf : Integrable (fun x => (x i - m i) * f x) (product m v)) :
    (∫ x, (x i - m i) * f x ∂product m v) = v * ∫ x, g x ∂product m v := by
  let μ := fun j => gaussianReal (m j) v
  have hm := resample μ i
  unfold product
  rw [integral_resample μ i hxf, integral_resample μ i hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(hm.integrable_comp_of_integrable hf).prod_right_ae,
    (hm.integrable_comp_of_integrable hg).prod_right_ae,
    (hm.integrable_comp_of_integrable hxf).prod_right_ae] with x hx hy hz
  simp only [Function.comp_apply, Function.update_self] at hz ⊢
  exact stein (m i) v _ _ (hd x) hx hy hz

/-- The bounded version requires joint measurability and uniform bounds,
without additional moment assumptions. -/
theorem stein_product_bounded (m : I → ℝ) (v : ℝ≥0) (i : I) (f g : (I → ℝ) → ℝ)
    (hd : ∀ x t, HasDerivAt (fun y => f (Function.update x i y)) (g (Function.update x i t)) t)
    (hm : Measurable f) (hm' : Measurable g)
    {C D : ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ D) :
    (∫ x, (x i - m i) * f x ∂product m v) = v * ∫ x, g x ∂product m v := by
  let μ := fun j => gaussianReal (m j) v
  have hid : Integrable (fun y : ℝ => y) (μ i) := (memLp_id_gaussianReal 1).integrable (by simp)
  have hi : Integrable (fun x => x i) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable hid
  have hfc : ∀ x, ‖f x‖ ≤ C := fun x => by simpa only [Real.norm_eq_abs] using hf x
  have hgc : ∀ x, ‖g x‖ ≤ D := fun x => by simpa only [Real.norm_eq_abs] using hg x
  apply stein_product m v i f g hd
  · unfold product
    exact .of_bound hm.aestronglyMeasurable C (ae_of_all _ hfc)
  · unfold product
    exact .of_bound hm'.aestronglyMeasurable D (ae_of_all _ hgc)
  · exact (hi.sub (integrable_const (m i))).mul_bdd hm.aestronglyMeasurable (ae_of_all _ hfc)

/-- Vector form, summed over the coordinates. It applies directly to the
divergences appearing in `eq:ibp` and `eq:weighted` at a fixed opposite field. -/
theorem stein_divergence (m : I → ℝ) (v : ℝ≥0) (f g : I → (I → ℝ) → ℝ)
    (hd : ∀ i x t, HasDerivAt (fun y => f i (Function.update x i y))
      (g i (Function.update x i t)) t)
    (hf : ∀ i, Integrable (f i) (product m v)) (hg : ∀ i, Integrable (g i) (product m v))
    (hxf : ∀ i, Integrable (fun x => (x i - m i) * f i x) (product m v)) :
    (∫ x, ∑ i, (x i - m i) * f i x ∂product m v) = v * ∫ x, ∑ i, g i x ∂product m v := by
  rw [integral_finsetSum _ (fun i _ => hxf i), integral_finsetSum _ (fun i _ => hg i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => stein_product m v i _ _ (hd i) (hf i) (hg i) (hxf i)

end GaussianMeasure
