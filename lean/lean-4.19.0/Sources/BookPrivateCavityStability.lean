module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral Set

/-- Homogeneous terminal survival profile for normalized initial count D. -/
noncomputable def benchmark (D t : ℝ) : ℝ := (Real.sqrt (1 + 2 * D * t))⁻¹

theorem benchmark_pos {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) :
    0 < benchmark D t := by
  unfold benchmark
  exact inv_pos.mpr (Real.sqrt_pos.2 (by positivity))

theorem benchmark_sq {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) :
    benchmark D t ^ 2 = (1 + 2 * D * t)⁻¹ := by
  unfold benchmark
  rw [inv_pow, Real.sq_sqrt (by positivity)]

theorem exp_half_log_sq {a : ℝ} (ha : 0 < a) :
    Real.exp (-(Real.log a) / 2) ^ 2 = a⁻¹ := by
  rw [pow_two, ← Real.exp_add, show -(Real.log a) / 2 + -(Real.log a) / 2 = -Real.log a by ring,
    Real.exp_neg, Real.exp_log ha]

theorem benchmark_eq_exp {D t : ℝ} (ha : 0 < 1 + 2 * D * t) :
    benchmark D t = Real.exp (-(Real.log (1 + 2 * D * t)) / 2) := by
  have h1 : 0 < benchmark D t := inv_pos.mpr (Real.sqrt_pos.2 ha)
  have h2 := Real.exp_pos (-(Real.log (1 + 2 * D * t)) / 2)
  have he : benchmark D t ^ 2 = (1 + 2 * D * t)⁻¹ := by
    unfold benchmark
    rw [inv_pow, Real.sq_sqrt ha.le]
  have hsq := exp_half_log_sq ha
  nlinarith [(sq_nonneg (benchmark D t - Real.exp (-(Real.log (1 + 2 * D * t)) / 2)))]

theorem benchmark_hasDerivAt {D t : ℝ} (ha : 0 < 1 + 2 * D * t) :
    HasDerivAt (benchmark D) (-D * benchmark D t ^ 3) t := by
  have ha' : HasDerivAt (fun t : ℝ => 1 + 2 * D * t) (2 * D) t := by
    have hd := ((hasDerivAt_id t).const_mul (2 * D)).const_add (1 : ℝ)
    rw [mul_one] at hd
    exact hd
  have hd := ((ha'.log ha.ne').const_mul (-1 / 2)).exp
  have he : (fun x => Real.exp ((-1 / 2) * Real.log (1 + 2 * D * x))) =ᶠ[nhds t]
      benchmark D := by
    have hc : ContinuousAt (fun t : ℝ => 1 + 2 * D * t) t := ha'.continuousAt
    filter_upwards [hc.eventually (lt_mem_nhds ha)] with x hx
    rw [benchmark_eq_exp (show 0 < 1 + 2 * D * x from hx)]
    ring_nf
  apply he.hasDerivAt_iff.mp
  convert hd using 1
  have hsq : benchmark D t ^ 2 = (1 + 2 * D * t)⁻¹ := by
    unfold benchmark
    rw [inv_pow, Real.sq_sqrt ha.le]
  rw [pow_succ, hsq, benchmark_eq_exp ha]
  rw [show (-1 / 2 : ℝ) * Real.log (1 + 2 * D * t) =
    -(Real.log (1 + 2 * D * t)) / 2 by ring]
  ring

/-- For a positive cubic decay path, reciprocal square removes the
nonlinearity exactly. Here d is the effective decay coefficient. -/
theorem cubic_reciprocal_square {q d : ℝ → ℝ} {t : ℝ} (hq : 0 < q t)
    (hd : HasDerivAt q (-d t * q t ^ 3) t) :
    HasDerivAt (fun s => (q s ^ 2)⁻¹) (2 * d t) t := by
  have hp := hd.pow 2
  convert hp.inv (pow_ne_zero _ hq.ne') using 1
  simp only [Pi.pow_apply]
  field_simp [hq.ne']; ring


theorem cubic_integrated {q d : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h0 : q 0 = 1)
    (hp : ∀ x ∈ Icc 0 t, 0 < q x)
    (hd : ∀ x ∈ Icc 0 t, HasDerivAt q (-d x * q x ^ 3) x)
    (hi : IntervalIntegrable d volume 0 t) :
    (q t ^ 2)⁻¹ = 1 + 2 * ∫ x in (0 : ℝ)..t, d x := by
  have hder : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s => (q s ^ 2)⁻¹) (2 * d x) x := by
    rw [uIcc_of_le ht]
    exact fun x hx => cubic_reciprocal_square (hp x hx) (hd x hx)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hi.const_mul 2)
  rw [intervalIntegral.integral_const_mul, h0, one_pow, inv_one] at hint
  linarith

theorem cubic_constant_unique {q : ℝ → ℝ} {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t)
    (h0 : q 0 = 1) (hp : ∀ x ∈ Icc 0 t, 0 < q x)
    (hd : ∀ x ∈ Icc 0 t, HasDerivAt q (-D * q x ^ 3) x) :
    q t = benchmark D t := by
  have h1 := cubic_integrated (q := q) (d := fun _ => D) ht h0 hp hd
    (intervalIntegrable_const)
  rw [intervalIntegral.integral_const] at h1
  simp only [sub_zero, smul_eq_mul] at h1
  have h2 : (q t ^ 2)⁻¹ = (benchmark D t ^ 2)⁻¹ := by
    rw [benchmark_sq hD ht, inv_inv, h1]
    ring
  have h3 := inv_injective h2
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h3).resolve_right
    (by
      have hqt := hp t ⟨ht, le_rfl⟩
      have hb := benchmark_pos hD ht
      linarith)

/-- Relative error in the effective cubic hazard does not grow with D or
the terminal time. This comparison does not establish the hazard error
for a coupled non-homogeneous catalogue: that requires the semigroup
and incidence estimates. -/
theorem cubic_relative_bracket {q d : ℝ → ℝ} {D t ε : ℝ}
    (hD : 0 ≤ D) (ht : 0 ≤ t) (_hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h0 : q 0 = 1) (hp : ∀ x ∈ Icc 0 t, 0 < q x)
    (hd : ∀ x ∈ Icc 0 t, HasDerivAt q (-d x * q x ^ 3) x)
    (hi : IntervalIntegrable d volume 0 t)
    (hb : ∀ x ∈ Icc 0 t, D * (1 - ε) ≤ d x ∧ d x ≤ D * (1 + ε)) :
    (1 - ε) * benchmark D t ≤ q t ∧ q t ≤ (1 + 2 * ε) * benchmark D t := by
  have hlo := intervalIntegral.integral_mono_on ht intervalIntegrable_const hi
    (fun x hx => (hb x hx).1)
  have hup := intervalIntegral.integral_mono_on ht hi intervalIntegrable_const
    (fun x hx => (hb x hx).2)
  rw [intervalIntegral.integral_const] at hlo hup
  simp only [sub_zero, smul_eq_mul] at hlo hup
  have hq := cubic_integrated ht h0 hp hd hi
  let X : ℝ := 1 + 2 * D * t
  let Y : ℝ := 1 + 2 * ∫ x in (0 : ℝ)..t, d x
  have hx : 0 < X := by dsimp [X]; positivity
  have hqt := hp t ⟨ht, le_rfl⟩
  have hy : 0 < Y := by
    change (q t ^ 2)⁻¹ = Y at hq
    rw [← hq]
    positivity
  change (q t ^ 2)⁻¹ = Y at hq
  have hqs : q t ^ 2 = Y⁻¹ := by rw [← hq, inv_inv]
  have hbs := benchmark_sq hD ht
  change benchmark D t ^ 2 = X⁻¹ at hbs
  have hlow : (1 - ε) * X ≤ Y := by
    dsimp [X, Y]
    linarith [show t * (D * (1 - ε)) = D * t * (1 - ε) by ring]
  have hupp : Y ≤ (1 + ε) * X := by
    dsimp [X, Y]
    linarith [show t * (D * (1 + ε)) = D * t * (1 + ε) by ring]
  have hεnn : 0 ≤ ε := _hε
  have hmain : 0 ≤ 1 - ε := by linarith
  have hpos : 0 ≤ 1 + 2 * ε := by positivity
  have hbpos := benchmark_pos hD ht
  constructor
  · have hcal : (1 - ε) ^ 2 * (1 + ε) ≤ 1 := by
      nlinarith [mul_nonneg hεnn hεnn, mul_nonneg (sq_nonneg ε) hmain]
    have hmul : (1 - ε) ^ 2 * Y ≤ X := calc
      _ ≤ (1 - ε) ^ 2 * ((1 + ε) * X) := mul_le_mul_of_nonneg_left hupp (sq_nonneg _)
      _ = ((1 - ε) ^ 2 * (1 + ε)) * X := by ring
      _ ≤ 1 * X := mul_le_mul_of_nonneg_right hcal hx.le
      _ = X := one_mul _
    have hs : ((1 - ε) * benchmark D t) ^ 2 ≤ q t ^ 2 := by
      rw [mul_pow, hbs, hqs, ← div_eq_mul_inv, ← one_div]
      exact (div_le_div_iff₀ hx hy).2 (by simpa using hmul)
    exact (sq_le_sq₀ (mul_nonneg hmain hbpos.le) hqt.le).mp hs
  · have hcal : 1 ≤ (1 + 2 * ε) ^ 2 * (1 - ε) := by
      nlinarith [mul_nonneg hεnn (show 0 ≤ 3 - 4 * ε ^ 2 by
        nlinarith [mul_nonneg hεnn hmain])]
    have hmul : X ≤ (1 + 2 * ε) ^ 2 * Y := calc
      X = 1 * X := (one_mul _).symm
      _ ≤ ((1 + 2 * ε) ^ 2 * (1 - ε)) * X := mul_le_mul_of_nonneg_right hcal hx.le
      _ = (1 + 2 * ε) ^ 2 * ((1 - ε) * X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
    have hs : q t ^ 2 ≤ ((1 + 2 * ε) * benchmark D t) ^ 2 := by
      rw [mul_pow, hbs, hqs, ← div_eq_mul_inv, ← one_div]
      exact (div_le_div_iff₀ hy hx).2 (by simpa using hmul)
    exact (sq_le_sq₀ hqt.le (mul_nonneg hpos hbpos.le)).mp hs


end JSP960.BookPrivateCavity
