module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# One-variable calculus for the Gaussian-pair comparison

This file gives the implication from the signed thermal identities and
Gaussian shift estimate `eq:shift` to the signed bound `eq:log`.
The function `F a r` already includes the disorder expectation. We use
actual derivatives and integrals. `Hypotheses` lists the inputs needed
from the probabilistic model, including differentiation under the integral.
-/

open MeasureTheory Set Real
namespace Interpolation

/-- Moments for `eq:signs`, the shift bound following `eq:translate`, `eq:ibp` and `eq:weighted`. -/
structure Moments where
  D : ℝ
  weightedD : ℝ
  Z : ℝ
  negZ : ℝ
  phiZ : ℝ

/-- Small-tilt inputs. The derivative in the correlation variable and the
first sign in `eq:signs` will also be used outside this half interval. -/
structure LocalData (lam r faa : ℝ) (m : Moments) : Prop where
  sign : m.weightedD ≤ 0
  shift : m.negZ ≤ 2 * √(exp 1)
  weight : m.phiZ ≤ 2 * m.Z + 2 * m.negZ
  ibp : m.Z = -lam * (1 - r ^ 2) * m.D
  ibpWeight : m.phiZ / (lam * (1 - r ^ 2)) = faa - m.weightedD / 2

/-- Eliminating both integration-by-parts expressions gives the differential
inequality, retaining the sign of the correlation derivative. -/
theorem pointwise {lam r fr faa : ℝ} {m : Moments} (hl : 0 < lam)
    (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (hfr : fr = lam ^ 2 * m.D / 2)
    (h : LocalData lam r faa m) :
    faa ≤ (-4 / lam ^ 2) * fr + 16 * √(exp 1) / (3 * lam) := by
  have hr2 : 3 / 4 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hp : 0 < lam * (1 - r ^ 2) := mul_pos hl (by linarith)
  have hb : m.phiZ ≤ 2 * m.Z + 4 * √(exp 1) := by linarith [h.weight, h.shift]
  calc
    faa ≤ m.phiZ / (lam * (1 - r ^ 2)) := by rw [h.ibpWeight]; linarith [h.sign]
    _ ≤ (2 * m.Z + 4 * √(exp 1)) / (lam * (1 - r ^ 2)) :=
      div_le_div_of_nonneg_right hb hp.le
    _ = (-4 / lam ^ 2) * fr + 4 * √(exp 1) / (lam * (1 - r ^ 2)) := by
      rw [h.ibp, hfr]
      have hrp : 0 < 1 - r ^ 2 := by linarith
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add_right
      apply (div_le_div_iff₀ hp (by linarith : 0 < 3 * lam)).2
      nlinarith only [mul_le_mul_of_nonneg_left hr2
        (mul_nonneg hl.le (sqrt_nonneg (exp 1)))]

/-- Average over the half interval, with its probability normalization. -/
noncomputable def avg (F : ℝ → ℝ → ℝ) (a : ℝ) : ℝ :=
  2 * ∫ r in (0 : ℝ)..1 / 2, F a r

noncomputable def first (F : ℝ → ℝ → ℝ) (a r : ℝ) : ℝ :=
  deriv (fun t => F t r) a

noncomputable def second (F : ℝ → ℝ → ℝ) (a r : ℝ) : ℝ :=
  deriv (fun t => first F t r) a

/-- No differentiability in correlation is assumed at 0 or 1. At fixed
correlation, the initial slope sign is an input after disorder averaging.
The small-tilt assumptions are needed only up to `lam / 2`. -/
structure Hypotheses (lam : ℝ) (F : ℝ → ℝ → ℝ) (M : ℝ → ℝ → Moments) : Prop where
  pos : 0 < lam
  bound : ∀ a, 0 ≤ a → ∀ r ∈ Icc (0 : ℝ) 1, |F a r| ≤ a
  continuous : ∀ a ∈ Icc (0 : ℝ) (lam / 2), ContinuousOn (F a) (Icc 0 1)
  sign : ∀ a ∈ Icc (0 : ℝ) (lam / 2), ∀ r ∈ Ioo (0 : ℝ) 1, (M a r).D ≤ 0
  corr : ∀ a ∈ Icc (0 : ℝ) (lam / 2), ∀ r ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (F a) (lam ^ 2 * (M a r).D / 2) r
  data : ∀ a ∈ Icc (0 : ℝ) (lam / 2), ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
    LocalData lam r (second F a r) (M a r)
  intCorr : ∀ a ∈ Icc (0 : ℝ) (lam / 2),
    IntervalIntegrable (deriv (F a)) volume 0 (1 / 2)
  intSecond : ∀ a ∈ Icc (0 : ℝ) (lam / 2),
    IntervalIntegrable (second F a) volume 0 (1 / 2)
  initial : ∀ r ∈ Ioo (0 : ℝ) (1 / 2), first F 0 r ≤ 0
  intInitial : IntervalIntegrable (first F 0) volume 0 (1 / 2)
  diffAvg : ∀ a ∈ Icc (0 : ℝ) (lam / 2), HasDerivAt (avg F) (avg (first F) a) a
  diffFirst : ∀ a ∈ Icc (0 : ℝ) (lam / 2),
    HasDerivAt (avg (first F)) (avg (second F) a) a

variable {lam : ℝ} {F : ℝ → ℝ → ℝ} {M : ℝ → ℝ → Moments}

private theorem half_le : (0 : ℝ) ≤ 1 / 2 := by norm_num

private theorem half_sub : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc_right (by norm_num)

/-- A sufficient condition for either exchange of differentiation and
averaging over correlation. Apply with `G = first F` and then `G = second F`.
A global bound on the tilt derivatives suffices, as expected for the first
moment and variance of an overlap in the unit ball. -/
theorem avg_deriv_of_bound {K : ℝ} {G : ℝ → ℝ → ℝ}
    (hi : ∀ a, IntervalIntegrable (F a) volume 0 (1 / 2))
    (hg : ∀ a, IntervalIntegrable (G a) volume 0 (1 / 2))
    (hb : ∀ a, ∀ r ∈ Icc (0 : ℝ) (1 / 2), |G a r| ≤ K)
    (hd : ∀ a, ∀ r ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt (fun t => F t r) (G a r) a)
    (a : ℝ) : HasDerivAt (avg F) (avg G a) a := by
  have sub : uIoc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) (1 / 2) := by
    rw [uIoc_of_le half_le]
    exact Ioc_subset_Icc_self
  have hx := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := a) (s := Set.univ) (bound := fun _ => K)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (intervalIntegrable_iff.mp (hi t)).aestronglyMeasurable)
    (hi a) (intervalIntegrable_iff.mp (hg a)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r hr t _ => by
      rw [Real.norm_eq_abs]; exact hb t r (sub hr))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun r hr t _ => hd t r (sub hr))
  exact hx.2.const_mul 2

/-- The argument also works at the singular endpoint `r = 1` by continuity. -/
theorem end_le_avg (h : Hypotheses lam F M) {a : ℝ} (ha : a ∈ Icc 0 (lam / 2)) :
    F a 1 ≤ avg F a := by
  have hanti : AntitoneOn (F a) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (h.continuous a ha)
    · rw [interior_Icc]
      exact fun r hr => (h.corr a ha r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(h.corr a ha r hr).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.sign a ha r hr)) (by norm_num)
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) half_le
    ((h.continuous a ha).mono half_sub)
  have hb := intervalIntegral.integral_mono_on half_le
    (intervalIntegrable_const (c := F a 1)) hi
    (fun r hr => hanti (half_sub hr) ⟨zero_le_one, le_rfl⟩ (half_sub hr).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  unfold avg
  linarith

/-- Fundamental theorem of calculus in `r`. The prefactor 8 includes the
normalization of the half interval. -/
theorem boundary (h : Hypotheses lam F M) {a : ℝ} (ha : a ∈ Icc 0 (lam / 2)) :
    avg (second F) a ≤
      8 / lam ^ 2 * (F a 0 - F a (1 / 2)) + 16 * √(exp 1) / (3 * lam) := by
  have hi := h.intCorr a ha
  have hi' := hi.const_mul (-4 / lam ^ 2)
  have hc : IntervalIntegrable (fun _ => 16 * √(exp 1) / (3 * lam))
      volume 0 (1 / 2 : ℝ) := intervalIntegrable_const
  have sub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 :=
    Ioo_subset_Ioo_right (by norm_num)
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo half_le
    (h.intSecond a ha) (hi'.add hc) (fun r hr =>
      pointwise h.pos (Ioo_subset_Icc_self hr) (h.corr a ha r (sub hr)).deriv (h.data a ha r hr))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le half_le
    ((h.continuous a ha).mono half_sub)
    (fun r hr => (h.corr a ha r (sub hr)).differentiableAt.hasDerivAt) hi
  rw [intervalIntegral.integral_add hi' hc, intervalIntegral.integral_const_mul,
    he, intervalIntegral.integral_const, smul_eq_mul] at hm
  unfold avg
  refine le_trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)) ?_
  exact le_of_eq (by ring)

/-- The sharp numerical bound used here only needs `sqrt e ≤ 27/16`. -/
theorem curvature (h : Hypotheses lam F M) {a : ℝ} (ha : a ∈ Icc 0 (lam / 2)) :
    avg (second F) a ≤ 17 / lam := by
  have hf := (abs_le.mp (h.bound a ha.1 0 ⟨le_rfl, zero_le_one⟩)).2
  have hg := (abs_le.mp (h.bound a ha.1 (1/2) ⟨half_le, by norm_num⟩)).1
  have he : √(exp 1) ≤ 27 / 16 := sqrt_le_iff.mpr ⟨by norm_num, by
    exact exp_one_lt_d9.le.trans (by norm_num)⟩
  have hp := h.pos
  refine (boundary h ha).trans ?_
  field_simp
  nlinarith only [hf, hg, ha.2, mul_le_mul_of_nonneg_left he hp.le]

theorem avg_zero (h : Hypotheses lam F M) : avg F 0 = 0 := by
  have he : ∀ r ∈ uIcc (0 : ℝ) (1 / 2), F 0 r = 0 := by
    rw [uIcc_of_le half_le]
    intro r hr
    exact abs_nonpos_iff.mp (h.bound 0 le_rfl r (half_sub hr))
  have hz : (∫ r in (0 : ℝ)..1 / 2, F 0 r) = ∫ _ in (0 : ℝ)..1 / 2, (0 : ℝ) :=
    intervalIntegral.integral_congr he
  unfold avg
  rw [hz]
  simp

theorem avg_slope (h : Hypotheses lam F M) : avg (first F) 0 ≤ 0 := by
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo half_le h.intInitial
    (intervalIntegrable_const (c := (0 : ℝ))) h.initial
  rw [intervalIntegral.integral_const, smul_zero] at hi
  unfold avg
  linarith

/-- Two applications of the one-dimensional mean value inequality.
The argument does not require continuous second derivatives. -/
theorem quadratic {G G' G'' : ℝ → ℝ} {L T : ℝ}
    (hG : ∀ t ∈ Icc 0 T, HasDerivAt G (G' t) t)
    (hG' : ∀ t ∈ Icc 0 T, HasDerivAt G' (G'' t) t)
    (hG'' : ∀ t ∈ Icc 0 T, G'' t ≤ L)
    (h0 : G 0 = 0) (hs : G' 0 ≤ 0) {a : ℝ} (ha : a ∈ Icc 0 T) :
    G a ≤ L / 2 * a ^ 2 := by
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ha.1.trans ha.2⟩
  have hlin (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => G' s - L * s) (G'' t - L) t :=
    (hG' t ht).fun_sub (hasDerivAt_const_mul L)
  have hm : AntitoneOn (fun s => G' s - L * s) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hlin t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hlin t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr (hG'' t (interior_subset ht)))
  have hq (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun s => G s - L / 2 * s ^ 2) (G' t - L * t) t := by
    refine ((hG t ht).fun_sub ((hasDerivAt_pow 2 t).const_mul (L / 2))).congr_deriv ?_
    norm_num
    ring
  have hn : AntitoneOn (fun s => G s - L / 2 * s ^ 2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hq t ht).continuousAt.continuousWithinAt)
      (f' := fun t => G' t - L * t)
      (fun t ht => (hq t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) T := interior_subset ht
    have hs' := hm hzero ht' ht'.1
    linarith
  have hb := hn hzero ha ha.1
  simpa [h0, sub_nonpos] using hb

/-- Twice the mean value inequality in the tilt variable gives the
slightly sharper constant `17/2` on the small-tilt interval. -/
theorem small_tilt (h : Hypotheses lam F M) {a : ℝ} (ha : a ∈ Icc 0 (lam / 2)) :
    F a 1 ≤ 17 / 2 * a ^ 2 / lam := by
  have hb := quadratic h.diffAvg h.diffFirst (fun _ hx => curvature h hx)
    (avg_zero h) (avg_slope h) ha
  exact (end_le_avg h ha).trans (hb.trans (le_of_eq (by ring)))

/-- `eq:log`, conditional on the explicit model inputs. -/
theorem gaussian_pair (h : Hypotheses lam F M) {a : ℝ} (ha : 0 ≤ a) :
    F a 1 ≤ 12 * a ^ 2 / lam := by
  have hl := h.pos
  rcases le_total a (lam / 2) with hs | hs
  · refine (small_tilt h ⟨ha, hs⟩).trans (div_le_div_of_nonneg_right ?_ hl.le)
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · refine (abs_le.mp (h.bound a ha 1 ⟨zero_le_one, le_rfl⟩)).2.trans ?_
    rw [le_div_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_right hs ha]

/-! ## Integral estimates used to assemble the local inputs -/

section Measures

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- After the Gaussian translation, the mass of a label is its original
second marginal times its shifted density. In the finite case `hrow` is
the comparison in `GaussianShift.gaussian_shift`. No particular Gaussian
law is needed for this last step. -/
theorem translated_bound [IsProbabilityMeasure μ] {V : Type*} [Fintype V]
    (mass penalty : Ω → V → ℝ) (hp : ∀ x v, 0 ≤ mass x v)
    (hrow : ∀ x, ∑ v, mass x v ≤ 1) (hb : ∀ x v, penalty x v ≤ 1 / 2)
    (hi : Integrable (fun x => ∑ v, mass x v * exp (penalty x v)) μ) :
    (∫ x, ∑ v, mass x v * exp (penalty x v) ∂μ) ≤ √(exp 1) := by
  have hm : ∀ x, ∑ v, mass x v * exp (penalty x v) ≤ √(exp 1) := by
    intro x
    calc
      _ ≤ ∑ v, mass x v * exp (1 / 2) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (hb x v)) (hp x v)
      _ ≤ _ := by
        rw [← Finset.sum_mul, exp_half]
        simpa using mul_le_mul_of_nonneg_right (hrow x) (sqrt_nonneg (exp 1))
  have h := integral_mono hi (integrable_const (√(exp 1))) hm
  simpa using h

/-- The two summands of `-Z` have exponential moments bounded by `sqrt e`.
Their positive sum controls the negative part of `Z` as shown after `eq:shift`. -/
theorem negative_bound (X Y : Ω → ℝ)
    (hs : Integrable (fun x => X x + Y x) μ)
    (hx : Integrable (fun x => exp (X x)) μ)
    (hy : Integrable (fun x => exp (Y x)) μ)
    (hx' : (∫ x, exp (X x) ∂μ) ≤ √(exp 1))
    (hy' : (∫ x, exp (Y x) ∂μ) ≤ √(exp 1)) :
    (∫ x, max (X x + Y x) 0 ∂μ) ≤ 2 * √(exp 1) := by
  have hi : Integrable (fun x => max (X x + Y x) 0) μ :=
    hs.sup (integrable_zero Ω ℝ μ)
  have hm : ∀ x, max (X x + Y x) 0 ≤ exp (X x) + exp (Y x) := by
    intro x
    exact max_le (by linarith [add_one_le_exp (X x), add_one_le_exp (Y x)])
      (add_nonneg (exp_pos _).le (exp_pos _).le)
  have hb := integral_mono hi (hx.add hy) hm
  simp only [Pi.add_apply, integral_add hx hy] at hb
  linarith

/-- Integrating the two pointwise cases `Z ≥ 0` and `Z ≤ 0`. -/
theorem weighted_bound (Z phi : Ω → ℝ) (hb : ∀ x, phi x ∈ Icc (0 : ℝ) 2)
    (hz : Integrable Z μ) (hi : Integrable (fun x => phi x * Z x) μ) :
    (∫ x, phi x * Z x ∂μ) ≤ 2 * (∫ x, Z x ∂μ) + 2 * ∫ x, max (-Z x) 0 ∂μ := by
  have hn : Integrable (fun x => max (-Z x) 0) μ :=
    hz.neg.sup (integrable_zero Ω ℝ μ)
  have hm : ∀ x, phi x * Z x ≤ 2 * Z x + 2 * max (-Z x) 0 := by
    intro x
    rcases le_total (Z x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h)]
      linarith [mul_nonpos_of_nonneg_of_nonpos (hb x).1 h]
    · rw [max_eq_right (neg_nonpos.mpr h)]
      linarith [mul_le_mul_of_nonneg_right (hb x).2 h]
  have h := integral_mono hi ((hz.const_mul (2 : ℝ)).add (hn.const_mul (2 : ℝ))) hm
  simp only [Pi.add_apply, integral_add (hz.const_mul (2 : ℝ)) (hn.const_mul (2 : ℝ)),
    integral_const_mul] at h
  exact h

/-- Assembly of the small-tilt input from exponential moments, the second
exchange sign and the two model-specific integration-by-parts identities. -/
theorem local_of_integrals {lam r faa : ℝ} (m : Moments) (X Y phi : Ω → ℝ)
    (hs : Integrable (fun x => X x + Y x) μ)
    (hx : Integrable (fun x => exp (X x)) μ)
    (hy : Integrable (fun x => exp (Y x)) μ)
    (hx' : (∫ x, exp (X x) ∂μ) ≤ √(exp 1))
    (hy' : (∫ x, exp (Y x) ∂μ) ≤ √(exp 1))
    (hp : ∀ x, phi x ∈ Icc (0 : ℝ) 2)
    (hi : Integrable (fun x => phi x * -(X x + Y x)) μ)
    (hz : m.Z = ∫ x, -(X x + Y x) ∂μ)
    (hn : m.negZ = ∫ x, max (X x + Y x) 0 ∂μ)
    (hw : m.phiZ = ∫ x, phi x * -(X x + Y x) ∂μ)
    (hd : m.weightedD ≤ 0)
    (hb : m.Z = -lam * (1 - r ^ 2) * m.D)
    (hb' : m.phiZ / (lam * (1 - r ^ 2)) = faa - m.weightedD / 2) :
    LocalData lam r faa m := by
  refine ⟨hd, ?_, ?_, hb, hb'⟩
  · rw [hn]
    exact negative_bound X Y hs hx hy hx' hy'
  · rw [hw, hz, hn]
    simpa only [neg_neg] using weighted_bound (fun x => -(X x + Y x)) phi hp hs.neg hi

end Measures

end Interpolation
