module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section

/-!
# Analytic and relative-query interfaces for the terminal maximum codegree

The floor-normalized book threshold, factorial growth, finite normalization,
and overlap-tail bounds are proved here. The two probability-limit
theorems are conditional: the genuine single-book survival estimate, the
relative disjoint two-book estimate, and the coarse intersecting two-book
estimate are external mathematical inputs, not supplied by this module.
-/

open Filter Topology
open scoped Topology

namespace JSP960.CodegreeAsymptotic

noncomputable section

/-- The deterministic book size at coefficient c. -/
def tipCount (c : ℝ) (n : ℕ) : ℕ :=
  ⌊c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))⌋₊

/-- Poisson benchmark for the number of books. -/
def bookMass (lambda0 : ℝ) (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n : ℝ)^2 * lambda0^(k n) / (2 * (((k n).factorial : ℕ) : ℝ))

private theorem logNat_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem logLogNat_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp logNat_atTop

private theorem logOver_atTop :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

private theorem scale_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := by
  have hZero := logOver_atTop.comp logNat_atTop
  refine tendsto_atTop.2 (fun b => ?_)
  have hb : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hSmall := hZero.eventually (Iio_mem_nhds (show 0 < (max b 1)⁻¹ from inv_pos.mpr hb))
  have hPos := logLogNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hPos' := logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hSmall, hPos, hPos'] with n hs hp hq
  change Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < (max b 1)⁻¹ at hs
  change 0 < Real.log (Real.log (n : ℝ)) at hp
  change 0 < Real.log (n : ℝ) at hq
  have h' : max b 1 < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    apply (lt_div_iff₀ hp).2
    have hs' := (div_lt_iff₀ hq).1 hs
    calc
      max b 1 * Real.log (Real.log (n : ℝ)) <
          max b 1 * ((max b 1)⁻¹ * Real.log (n : ℝ)) :=
          mul_lt_mul_of_pos_left hs' hb
      _ = Real.log (n : ℝ) := by rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  exact (le_max_left b 1).trans h'.le

private theorem tipCount_ratio_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (tipCount c n : ℝ) /
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) atTop (𝓝 c) := by
  let h : ℕ → ℝ := fun n => Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  have hf : Tendsto (fun n => (⌊c * h n⌋₊ : ℝ) / (c * h n)) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp (scale_atTop.const_mul_atTop hc)
  have hMult := hf.mul_const c
  rw [one_mul] at hMult
  refine hMult.congr' ?_
  filter_upwards [scale_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  have hn' : h n ≠ 0 := ne_of_gt hn
  change (tipCount c n : ℝ) / (c * h n) * c = (tipCount c n : ℝ) / h n
  field_simp [hc.ne', hn']

private theorem tipCountNat_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (tipCount c) atTop atTop :=
  (tendsto_nat_floor_atTop (α := ℝ)).comp (scale_atTop.const_mul_atTop hc)

theorem tipCount_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (tipCount c n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp logLogNat_atTop
  have hh := (tipCount_ratio_scale hc).mul hi
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [logLogNat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n h1 h2
  change 0 < Real.log (Real.log (n : ℝ)) at h1
  change 0 < Real.log (n : ℝ) at h2
  dsimp
  field_simp [h1.ne', h2.ne']

private theorem log_tipCount_div_loglog {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (tipCount c n : ℝ) /
      Real.log (Real.log (n : ℝ))) atTop (𝓝 1) := by
  let z : ℕ → ℝ := fun n => Real.log (n : ℝ)
  let l : ℕ → ℝ := fun n => Real.log (z n)
  let s : ℕ → ℝ := fun n => z n / l n
  let R : ℕ → ℝ := fun n => (tipCount c n : ℝ) / s n
  have hR : Tendsto R atTop (𝓝 c) := tipCount_ratio_scale hc
  have hSm : Tendsto (fun n => Real.log (l n) / l n) atTop (𝓝 0) :=
    logOver_atTop.comp logLogNat_atTop
  have hRt : Tendsto (fun n => Real.log (R n) * (l n)⁻¹) atTop (𝓝 0) := by
    simpa using (hR.log hc.ne').mul (tendsto_inv_atTop_zero.comp logLogNat_atTop)
  have hh := (hRt.add (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))).sub hSm
  rw [zero_add, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    logLogNat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    (tipCountNat_atTop hc).eventually (eventually_gt_atTop (0 : ℕ))] with n hz hl hk
  have hz' : 0 < z n := hz
  have hl' : 0 < l n := hl
  have hs' : 0 < s n := div_pos hz' hl'
  have hk' : 0 < (tipCount c n : ℝ) := by exact_mod_cast hk
  have hRa : R n ≠ 0 := (div_pos hk' hs').ne'
  have hRs : R n * s n = (tipCount c n : ℝ) := div_mul_cancel₀ _ hs'.ne'
  have hlogS : Real.log (s n) = l n - Real.log (l n) := Real.log_div hz'.ne' hl'.ne'
  change Real.log (R n) * (l n)⁻¹ + 1 - Real.log (l n) / l n =
    Real.log (tipCount c n : ℝ) / l n
  rw [← hRs, Real.log_mul hRa hs'.ne', hlogS]
  field_simp [hl'.ne']; ring

/-- The floor-rounded logarithmic scale has the expected Stirling input. -/
theorem tipCount_mul_log_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (tipCount c n : ℝ) * Real.log (tipCount c n : ℝ) /
      Real.log (n : ℝ)) atTop (𝓝 c) := by
  have hh := (tipCount_ratio_scale hc).mul (log_tipCount_div_loglog hc)
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [logLogNat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n h1 h2
  change 0 < Real.log (Real.log (n : ℝ)) at h1
  change 0 < Real.log (n : ℝ) at h2
  field_simp [h1.ne', h2.ne']

end

end JSP960.CodegreeAsymptotic

namespace JSP960.CodegreeAsymptotic

noncomputable section

/-- An elementary Stirling squeeze sufficient at the logarithmic book scale. -/
theorem log_factorial_bounds (m : ℕ) :
    (m : ℝ) * Real.log (m : ℝ) - m ≤ Real.log (m.factorial : ℝ) ∧
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst m; norm_num
    have hM : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hF : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hM1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hLog : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log hM (by linarith)
    have h₁ : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hM1 hM)
      rw [Real.log_div hM1.ne' hM.ne'] at h
      have hh := mul_le_mul_of_nonneg_left h hM.le
      calc
        _ ≤ (m : ℝ) * (((m : ℝ) + 1) / m - 1) := hh
        _ = 1 := by field_simp [hM.ne']; ring
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hM1.ne' hF]
    have h₂ := mul_le_mul_of_nonneg_left hLog hM.le
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2]

theorem tipCount_log_factorial_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log ((tipCount c n).factorial : ℝ) /
      Real.log (n : ℝ)) atTop (𝓝 c) := by
  have hUpper := tipCount_mul_log_div_log hc
  have hLower := hUpper.sub (tipCount_div_log hc)
  rw [sub_zero] at hLower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
  · filter_upwards [logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    have hn' : 0 < Real.log (n : ℝ) := hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (log_factorial_bounds (tipCount c n)).1 hn'.le
  · filter_upwards [logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    have hn' : 0 < Real.log (n : ℝ) := hn
    exact div_le_div_of_nonneg_right (log_factorial_bounds (tipCount c n)).2 hn'.le

theorem log_bookMass_rate {c lambda0 : ℝ} (hc : 0 < c) (hLam : 0 < lambda0) :
    Tendsto (fun n : ℕ => Real.log (bookMass lambda0 (tipCount c) n) /
      Real.log (n : ℝ)) atTop (𝓝 (2 - c)) := by
  have hA := (tipCount_div_log hc).mul_const (Real.log lambda0)
  rw [zero_mul] at hA
  have hD : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_zero.comp logNat_atTop).const_mul (Real.log 2)
    simpa [div_eq_mul_inv] using ht
  have hh := ((hA.const_add (2 : ℝ)).sub hD).sub (tipCount_log_factorial_div_log hc)
  rw [add_zero, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn' : (0 : ℝ) < (n : ℝ) := by linarith
  have hnlog' : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  have hp : (0 : ℝ) < (tipCount c n).factorial := by exact_mod_cast Nat.factorial_pos _
  have hDen : 0 < 2 * ((tipCount c n).factorial : ℝ) := by positivity
  rw [bookMass, Real.log_div (mul_ne_zero (pow_ne_zero _ hn'.ne') (pow_ne_zero _ hLam.ne'))
    hDen.ne', Real.log_mul (pow_ne_zero _ hn'.ne') (pow_ne_zero _ hLam.ne'),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne', Real.log_pow, Real.log_pow]
  field_simp [hnlog']; ring

end

end JSP960.CodegreeAsymptotic

namespace JSP960.CodegreeAsymptotic

noncomputable section

private theorem tipCount_log_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (tipCount c n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
  have ht := (log_tipCount_div_loglog hc).mul (logOver_atTop.comp logNat_atTop)
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [logLogNat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n h1 h2
  change 0 < Real.log (Real.log (n : ℝ)) at h1
  change 0 < Real.log (n : ℝ) at h2
  change Real.log (tipCount c n : ℝ) / Real.log (Real.log (n : ℝ)) *
      (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) = _
  field_simp [h1.ne', h2.ne']

private theorem tipCount_sqrt_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.sqrt (tipCount c n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tipCount_div_log hc)
  · filter_upwards [logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    exact div_nonneg (Real.sqrt_nonneg _) hn.le
  · filter_upwards [logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      (tipCountNat_atTop hc).eventually (eventually_ge_atTop (1 : ℕ))] with n hn hk
    have hk' : (1 : ℝ) ≤ (tipCount c n : ℝ) := by exact_mod_cast hk
    have hSq : Real.sqrt (tipCount c n : ℝ) ≤ (tipCount c n : ℝ) := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith
    exact div_le_div_of_nonneg_right hSq hn.le

/-- Negative log exponent on the n-scale implies a sequence goes to zero. -/
theorem tendsto_zero_of_negative_log_rate {f : ℕ → ℝ} {a : ℝ} (ha : a < 0)
    (hpos : ∀ᶠ n in atTop, 0 < f n)
    (h : Tendsto (fun n => Real.log (f n) / Real.log (n : ℝ)) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 0) := by
  have hLog : Tendsto (fun n => Real.log (f n)) atTop atBot := by
    refine tendsto_atBot.2 (fun b => ?_)
    have hBelow := h.eventually (Iio_mem_nhds (show a < a/2 by linarith))
    have hAbove := (logNat_atTop.const_mul_atTop (show 0 < -(a/2) by linarith)).eventually
      (eventually_ge_atTop (-b))
    have hP := logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))
    filter_upwards [hBelow, hAbove, hP] with n hd hu hn
    change Real.log (f n) / Real.log (n : ℝ) < a / 2 at hd
    have hd' := (div_lt_iff₀ hn).1 hd
    change -b ≤ -(a / 2) * Real.log (n : ℝ) at hu
    nlinarith
  refine (Real.tendsto_exp_atBot.comp hLog).congr' ?_
  filter_upwards [hpos] with n hn using Real.exp_log hn

/-- Positive log exponent on the n-scale implies a sequence diverges. -/
theorem tendsto_top_of_positive_log_rate {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hpos : ∀ᶠ n in atTop, 0 < f n)
    (h : Tendsto (fun n => Real.log (f n) / Real.log (n : ℝ)) atTop (𝓝 a)) :
    Tendsto f atTop atTop := by
  have hLog : Tendsto (fun n => Real.log (f n)) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    have hAbove := h.eventually (Ioi_mem_nhds (show a/2 < a by linarith))
    have hBelow := (logNat_atTop.const_mul_atTop (show 0 < a/2 by linarith)).eventually
      (eventually_ge_atTop b)
    have hP := logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))
    filter_upwards [hAbove, hBelow, hP] with n hd hu hn
    change a / 2 < Real.log (f n) / Real.log (n : ℝ) at hd
    have hd' := (lt_div_iff₀ hn).1 hd
    change b ≤ (a / 2) * Real.log (n : ℝ) at hu
    nlinarith
  refine (Real.tendsto_exp_atTop.comp hLog).congr' ?_
  filter_upwards [hpos] with n hn using Real.exp_log hn

private theorem bookMass_eventually_pos (k : ℕ → ℕ) {lambda0 : ℝ} (hLam : 0 < lambda0) :
    ∀ᶠ n in atTop, 0 < bookMass lambda0 k n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hf : (0 : ℝ) < (k n).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold bookMass
  positivity

theorem bookMass_tendsto_zero {c lambda0 : ℝ} (hc : 2 < c) (hLam : 0 < lambda0) :
    Tendsto (bookMass lambda0 (tipCount c)) atTop (𝓝 0) :=
  tendsto_zero_of_negative_log_rate (by linarith) (bookMass_eventually_pos _ hLam)
    (log_bookMass_rate (by linarith) hLam)

theorem bookMass_tendsto_top {c lambda0 : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hLam : 0 < lambda0) :
    Tendsto (bookMass lambda0 (tipCount c)) atTop atTop :=
  tendsto_top_of_positive_log_rate (by linarith) (bookMass_eventually_pos _ hLam)
    (log_bookMass_rate hc hLam)

/-- Distinct-anchor overlap budget, including the coarse multiplier L. -/
theorem distinct_anchor_budget_vanishes {c : ℝ} (hc : 0 < c)
    (L : ℕ → ℝ) (hL : ∀ᶠ n in atTop, 0 < L n)
    (hRate : Tendsto (fun n : ℕ => Real.log (L n) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => L n * (tipCount c n : ℝ)^4 / n) atTop (𝓝 0) := by
  apply tendsto_zero_of_negative_log_rate (a := -1) (by norm_num)
  · filter_upwards [hL, eventually_gt_atTop (0 : ℕ),
      (tipCountNat_atTop hc).eventually (eventually_gt_atTop (0 : ℕ))] with n hL' hn hk
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hk' : (0 : ℝ) < (tipCount c n : ℝ) := by exact_mod_cast hk
    positivity
  · have hK := (tipCount_log_div_log hc).const_mul (4 : ℝ)
    rw [mul_zero] at hK
    have hh := (hRate.add hK).sub_const (1 : ℝ)
    rw [add_zero, zero_sub] at hh
    refine hh.congr' ?_
    filter_upwards [hL, eventually_gt_atTop (1 : ℕ),
      (tipCountNat_atTop hc).eventually (eventually_gt_atTop (0 : ℕ))] with n hL' hn hk
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn' : (0 : ℝ) < (n : ℝ) := by linarith
    have hk' : (0 : ℝ) < (tipCount c n : ℝ) := by exact_mod_cast hk
    have hnlog' := (Real.log_pos hn1).ne'
    rw [Real.log_div (mul_ne_zero hL'.ne' (pow_ne_zero _ hk'.ne')) hn'.ne',
      Real.log_mul hL'.ne' (pow_ne_zero _ hk'.ne'), Real.log_pow]
    field_simp [hnlog']; ring

/-- Same-anchor overlap budget: the Bessel-series overhead has already been
bounded by exp(C sqrt k); it is subpolynomial, whereas the first moment
has a fixed positive exponent. -/
theorem same_anchor_budget_vanishes {c lambda0 : ℝ} (hc : 0 < c) (hc2 : c < 2)
    (hLam : 0 < lambda0) (C : ℝ) (L : ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hRate : Tendsto (fun n : ℕ => Real.log (L n) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => L n * Real.exp (C * Real.sqrt (tipCount c n : ℝ)) /
      bookMass lambda0 (tipCount c) n) atTop (𝓝 0) := by
  have hPos := bookMass_eventually_pos (tipCount c) hLam
  apply tendsto_zero_of_negative_log_rate (a := -(2 - c)) (by linarith)
  · filter_upwards [hL, hPos] with n hL' hp
    positivity
  · have hK := (tipCount_sqrt_div_log hc).const_mul C
    rw [mul_zero] at hK
    have hh := (hRate.add hK).sub (log_bookMass_rate hc hLam)
    rw [add_zero, zero_sub] at hh
    refine hh.congr' ?_
    filter_upwards [hL, hPos, logNat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hL' hp hn
    have hn' : 0 < Real.log (n : ℝ) := hn
    have he := (Real.exp_pos (C * Real.sqrt (tipCount c n : ℝ))).ne'
    rw [Real.log_div (mul_ne_zero hL'.ne' he) hp.ne',
      Real.log_mul hL'.ne' he, Real.log_exp]
    field_simp [hn'.ne']

end

end JSP960.CodegreeAsymptotic

namespace JSP960.CodegreeAsymptotic

noncomputable section

/-- One finite normalized second-moment estimate. The inequalities are the
interface to single-book and two-book survival estimates on a common good
prefix, not claims that the random deletion process meets them in Lean. -/
theorem failure_le_of_relative_moments
    {mass first second prob lowerErr upperErr : ℝ}
    (hMass : 0 < mass) (hErr : lowerErr ≤ 1)
    (hUE : 0 ≤ upperErr) (hProb0 : 0 ≤ prob) (hProb1 : prob ≤ 1)
    (hLower : (1 - lowerErr) * mass ≤ first)
    (hUpper : second ≤ (1 + upperErr) * mass^2)
    (hCS : first^2 ≤ prob * second) :
    1 - prob ≤ 2 * lowerErr + upperErr := by
  have hlow0 : 0 ≤ (1 - lowerErr) * mass :=
    mul_nonneg (sub_nonneg.mpr hErr) hMass.le
  have hfirst0 : 0 ≤ first := hlow0.trans hLower
  have hSq : ((1 - lowerErr) * mass)^2 ≤ first^2 := by
    simpa only [pow_two] using mul_le_mul hLower hLower hlow0 hfirst0
  have hNorm : (1 - lowerErr)^2 ≤ prob * (1 + upperErr) := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < mass^2)).mp
    calc
      (1 - lowerErr)^2 * mass^2 = ((1 - lowerErr) * mass)^2 := by ring
      _ ≤ first^2 := hSq
      _ ≤ prob * second := hCS
      _ ≤ prob * ((1 + upperErr) * mass^2) := mul_le_mul_of_nonneg_left hUpper hProb0
      _ = prob * (1 + upperErr) * mass^2 := by ring
  have hLoss : 0 ≤ upperErr * (1 - prob) := mul_nonneg hUE (sub_nonneg.mpr hProb1)
  nlinarith [sq_nonneg lowerErr]

/-- Second-moment lower side at c < 2, conditional on the actual law's
first- and second-moment estimates. The two overlap weights are explicit
and need no further asymptotic input. -/
theorem lower_probability_tendsto_one_of_book_moments
    {c lambda0 : ℝ} (hc : 0 < c) (hc2 : c < 2) (hLam : 0 < lambda0)
    (C : ℝ) {Cd : ℝ} (hCd : 0 ≤ Cd)
    (L first second hit lowerErr disjointErr : ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hRate : Tendsto (fun n : ℕ => Real.log (L n) / Real.log (n : ℝ)) atTop (𝓝 0))
    (hLowErr : Tendsto lowerErr atTop (𝓝 0))
    (hDisjErr : Tendsto disjointErr atTop (𝓝 0))
    (hDisjNonneg : ∀ᶠ n in atTop, 0 ≤ disjointErr n)
    (hHit : ∀ᶠ n in atTop, 0 ≤ hit n ∧ hit n ≤ 1)
    (hFirst : ∀ᶠ n in atTop, (1 - lowerErr n) *
      bookMass lambda0 (tipCount c) n ≤ first n)
    (hSecond : ∀ᶠ n in atTop, second n ≤
      (1 + (disjointErr n +
        Cd * (L n * (tipCount c n : ℝ)^4 / n) +
        L n * Real.exp (C * Real.sqrt (tipCount c n : ℝ)) /
          bookMass lambda0 (tipCount c) n)) *
        (bookMass lambda0 (tipCount c) n)^2)
    (hCS : ∀ᶠ n in atTop, (first n)^2 ≤ hit n * second n) :
    Tendsto hit atTop (𝓝 1) := by
  let mass : ℕ → ℝ := bookMass lambda0 (tipCount c)
  let upperErr : ℕ → ℝ := fun n => disjointErr n +
       Cd * (L n * (tipCount c n : ℝ)^4 / n) +
       L n * Real.exp (C * Real.sqrt (tipCount c n : ℝ)) / mass n
  have hA := (distinct_anchor_budget_vanishes hc L hL hRate).const_mul Cd
  have hB := same_anchor_budget_vanishes hc hc2 hLam C L hL hRate
  have hT : Tendsto upperErr atTop (𝓝 0) := by
    simpa [upperErr, mass] using (hDisjErr.add hA).add hB
  have hLt := hLowErr.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hPos := bookMass_eventually_pos (tipCount c) hLam
  have hδU : ∀ᶠ n in atTop, 0 ≤ upperErr n := by
    filter_upwards [hDisjNonneg, hL, hPos] with n hd hl hm
    have hm' : 0 < mass n := hm
    unfold upperErr
    positivity
  have hLo : ∀ᶠ n in atTop, 1 - (2 * lowerErr n + upperErr n) ≤ hit n := by
    filter_upwards [hLt, hPos, hHit, hδU, hFirst, hSecond, hCS] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have h₁' : lowerErr n < 1 := h₁
    have hUsed := failure_le_of_relative_moments h₂ h₁'.le h₄ h₃.1 h₃.2 h₅ h₆ h₇
    linarith
  have hLower : Tendsto (fun n => 1 - (2 * lowerErr n + upperErr n)) atTop (𝓝 1) := by
    simpa using ((hLowErr.const_mul (2 : ℝ)).add hT).const_sub (1 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds hLo
    (hHit.mono (fun _ h => h.2))

/-- First-moment upper side at c > 2, conditional on the genuine single-book
upper input. The additional bad-prefix probability is kept separate. -/
theorem upper_probability_tendsto_zero_of_book_moment
    {c lambda0 : ℝ} (hc : 2 < c) (hLam : 0 < lambda0)
    (hit err bad : ℕ → ℝ)
    (hErr : Tendsto err atTop (𝓝 0)) (hBad : Tendsto bad atTop (𝓝 0))
    (hPos : ∀ᶠ n in atTop, 0 ≤ hit n)
    (hUnion : ∀ᶠ n in atTop,
      hit n ≤ bad n + (1 + err n) * bookMass lambda0 (tipCount c) n) :
    Tendsto hit atTop (𝓝 0) := by
  have ht := hErr.const_add (1 : ℝ)
  have hHi : Tendsto (fun n => bad n + (1 + err n) * bookMass lambda0 (tipCount c) n)
      atTop (𝓝 0) := by
    simpa using hBad.add (ht.mul (bookMass_tendsto_zero hc hLam))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHi hPos hUnion

end

end JSP960.CodegreeAsymptotic

namespace JSP960.CodegreeAsymptotic

noncomputable section

/-- The exact independent-edge expected number of labelled books when
each edge has squared probability lambda0/n. -/
def exactBookMass (lambda0 : ℝ) (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n.choose 2 : ℝ) * ((n - 2).choose (k n) : ℝ) * (lambda0 / n)^(k n)

private theorem descRatio_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : k + 1 ≤ n) :
    1 - (k : ℝ) * ((k : ℝ) + 1) / n ≤
      ((n - 2).descFactorial k : ℝ) / (n : ℝ)^k ∧
    ((n - 2).descFactorial k : ℝ) / (n : ℝ)^k ≤ 1 := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk' : k ≤ n - 2 + 1 := by omega
  have hBase : ((n - 2 + 1 - k : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
    rw [Nat.cast_sub hk', Nat.cast_add, Nat.cast_sub hn]
    norm_num
    ring
  have hNatLo := Nat.pow_sub_le_descFactorial (n - 2) k
  have hLo : ((n : ℝ) - k - 1)^k ≤ ((n - 2).descFactorial k : ℝ) := by
    rw [← hBase, ← Nat.cast_pow]
    exact_mod_cast hNatLo
  have hA : 0 ≤ ((n : ℝ) - k - 1) / n := by
    have hk'' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
    exact div_nonneg (by linarith) hn'.le
  have hBern := one_add_mul_sub_le_pow (show -1 ≤ ((n : ℝ) - k - 1) / n by linarith) k
  have hRewrite : 1 + (k : ℝ) * (((n : ℝ) - k - 1) / n - 1) =
      1 - (k : ℝ) * ((k : ℝ) + 1) / n := by
    field_simp [hn'.ne']
    ring
  rw [hRewrite, div_pow] at hBern
  refine ⟨hBern.trans (div_le_div_of_nonneg_right hLo (by positivity)), ?_⟩
  have hNatHi : (n - 2).descFactorial k ≤ n^k :=
     (Nat.descFactorial_le_pow (n - 2) k).trans (Nat.pow_le_pow_left (Nat.sub_le n 2) k)
  have hHi : ((n - 2).descFactorial k : ℝ) ≤ (n : ℝ)^k := by exact_mod_cast hNatHi
  exact (div_le_one (pow_pos hn' _)).2 hHi

private theorem tipCount_quad_over_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (tipCount c n : ℝ) * ((tipCount c n : ℝ) + 1) / n)
      atTop (𝓝 0) := by
  have hR : Tendsto (fun n : ℕ => Real.log (1 : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0) := by simp
  have hCu := (distinct_anchor_budget_vanishes hc (fun _ => 1)
      (Filter.Eventually.of_forall (fun _ => by norm_num)) hR).const_mul (2 : ℝ)
  have hCu' : Tendsto (fun n : ℕ => (2 : ℝ) * ((tipCount c n : ℝ)^4 / n))
      atTop (𝓝 0) := by simpa using hCu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCu'
  · exact Filter.Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [(tipCountNat_atTop hc).eventually (eventually_ge_atTop (1 : ℕ)),
      eventually_gt_atTop (0 : ℕ)] with n hk hn
    have hk' : (1 : ℝ) ≤ (tipCount c n : ℝ) := by exact_mod_cast hk
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn'.le
    have hx : (tipCount c n : ℝ) + 1 ≤ 2 * (tipCount c n : ℝ) := by linarith
    have hSq : (1 : ℝ) ≤ (tipCount c n : ℝ)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ (tipCount c n : ℝ) by positivity)
    have hF := mul_le_mul_of_nonneg_left hSq
      (show (0 : ℝ) ≤ 2 * (tipCount c n : ℝ)^2 by positivity)
    nlinarith

theorem descRatio_tendsto_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ((n - 2).descFactorial (tipCount c n) : ℝ) /
      (n : ℝ)^(tipCount c n)) atTop (𝓝 1) := by
  have hQ := tipCount_quad_over_nat hc
  have h := hQ.const_sub (1 : ℝ)
  rw [sub_zero] at h
  have hEventually := hQ.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hBounds : ∀ᶠ n in atTop,
      1 - (tipCount c n : ℝ) * ((tipCount c n : ℝ) + 1) / n ≤
        ((n - 2).descFactorial (tipCount c n) : ℝ) / (n : ℝ)^(tipCount c n) ∧
      ((n - 2).descFactorial (tipCount c n) : ℝ) / (n : ℝ)^(tipCount c n) ≤ 1 := by
    filter_upwards [hEventually, eventually_ge_atTop (2 : ℕ),
      (tipCountNat_atTop hc).eventually (eventually_ge_atTop (1 : ℕ))] with n hR hn hk
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hk' : (1 : ℝ) ≤ (tipCount c n : ℝ) := by exact_mod_cast hk
    have hR' : (tipCount c n : ℝ) * ((tipCount c n : ℝ) + 1) / n < 1 := hR
    have hMul := (div_lt_iff₀ hn').1 hR'
    have hSize : (tipCount c n : ℝ) + 1 ≤ (n : ℝ) := by nlinarith
    exact descRatio_bounds hn (by exact_mod_cast hSize)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (hBounds.mono fun _ h => h.1) (hBounds.mono fun _ h => h.2)

theorem exactBookMass_relative {c lambda0 : ℝ} (hc : 0 < c) (hLam : 0 < lambda0) :
    Tendsto (fun n : ℕ => exactBookMass lambda0 (tipCount c) n /
      bookMass lambda0 (tipCount c) n) atTop (𝓝 1) := by
  have hAnch := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_sub (1 : ℝ)
  rw [sub_zero] at hAnch
  have hBoth := hAnch.mul (descRatio_tendsto_one hc)
  rw [one_mul] at hBoth
  refine hBoth.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let k := tipCount c n
  have hFact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hNat := Nat.descFactorial_eq_factorial_mul_choose (n - 2) k
  have hDesc : ((n - 2).descFactorial k : ℝ) =
      (k.factorial : ℝ) * ((n - 2).choose k : ℝ) := by exact_mod_cast hNat
  change (1 - (1 : ℝ) / n) * (((n - 2).descFactorial k : ℝ) / (n : ℝ)^k) =
    (n.choose 2 : ℝ) * ((n - 2).choose k : ℝ) * (lambda0 / n)^k /
      ((n : ℝ)^2 * lambda0^k / (2 * (k.factorial : ℝ)))
  rw [Nat.cast_choose_two, hDesc, div_pow]
  field_simp [hN, hFact, hLam.ne']

end

end JSP960.CodegreeAsymptotic

namespace JSP960.CodegreeAsymptotic

open scoped BigOperators

/-- The same-anchor hypergeometric sum, after dividing by the identical-book
term, has no larger than subexponential overhead. -/
theorem sameAnchor_series_bound {lambda0 : ℝ} (hl : 0 ≤ lambda0) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * lambda0^j / j.factorial) ≤
      Real.exp (2 * Real.sqrt (lambda0 * k)) := by
  let y := Real.sqrt (lambda0 * k)
  let a : ℕ → ℝ := fun j => y^j / j.factorial
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ha : ∀ j, 0 ≤ a j := fun j => by
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    unfold a
    positivity
  have hCastFact (j : ℕ) : (j.factorial : ℝ) > 0 := by exact_mod_cast Nat.factorial_pos j
  have hSummable : Summable a := NormedSpace.expSeries_div_summable y
  have hSumExp : (∑' j, a j) = Real.exp y := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hPartial : (∑ j ∈ Finset.range (k + 1), a j) ≤ Real.exp y := by
    rw [← hSumExp]
    exact hSummable.sum_le_tsum _ (fun j _ => ha j)
  have hPartialNonneg : 0 ≤ (∑ j ∈ Finset.range (k + 1), a j) :=
    Finset.sum_nonneg fun j _ => ha j
  have hY2 : y^2 = lambda0 * (k : ℝ) := Real.sq_sqrt (by positivity)
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), (a j)^2 := by
      apply Finset.sum_le_sum
      intro j _
      have hm : ((k.choose j : ℕ) : ℝ) * (j.factorial : ℝ) ≤ (k : ℝ)^j := by
        exact_mod_cast
          (show k.choose j * j.factorial ≤ k^j by
            rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow k j)
      have hC := (le_div_iff₀ (hCastFact j)).2 hm
      have hW : 0 ≤ lambda0^j / j.factorial := by positivity
      calc
        _ = (k.choose j : ℝ) * (lambda0^j / j.factorial) := mul_div_assoc _ _ _
        _ ≤ ((k : ℝ)^j / j.factorial) * (lambda0^j / j.factorial) :=
          mul_le_mul_of_nonneg_right hC hW
        _ = (a j)^2 := by
          unfold a
          have hyy : y * y = lambda0 * (k : ℝ) := by simpa only [pow_two] using hY2
          rw [pow_two, div_mul_div_comm, div_mul_div_comm, ← mul_pow, ← mul_pow,
            ← pow_two, hyy, mul_comm (k : ℝ) lambda0]
    _ ≤ (∑ j ∈ Finset.range (k + 1), a j)^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => ha j
    _ ≤ (Real.exp y)^2 := pow_le_pow_left₀ hPartialNonneg hPartial 2
    _ = Real.exp (2 * Real.sqrt (lambda0 * k)) := by
      change (Real.exp y)^2 = Real.exp (2*y)
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

end JSP960.CodegreeAsymptotic

namespace JSP960.CodegreeAsymptotic

open scoped BigOperators

/-- For a uniform k-tip set on N available sites, this is its exact
same-anchor overlap moment divided by the identical-tip contribution.
Here j counts newly chosen tips. The proof does not add a finite-size
approximation loss to this bound. -/
theorem sameAnchor_hypergeometric_sum_bound {lambda0 : ℝ} (hl : 0 ≤ lambda0)
    {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * ((N - k).choose j : ℝ) * (lambda0 / N)^j) ≤
      Real.exp (2 * Real.sqrt (lambda0 * k)) := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sameAnchor_series_bound hl k)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hFac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos _
  have hChoose : ((N - k).choose j : ℝ) * (j.factorial : ℝ) ≤ (N : ℝ)^j := by
    exact_mod_cast
      (show (N - k).choose j * j.factorial ≤ N^j by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact (Nat.descFactorial_le_pow (N - k) j).trans (Nat.pow_le_pow_left (Nat.sub_le N k) j))
  have hC := (le_div_iff₀ hFac).2 hChoose
  have hP : 0 ≤ (lambda0 / (N : ℝ))^j := pow_nonneg (div_nonneg hl hN'.le) _
  have hq : (k.choose j : ℝ) ≥ 0 := by positivity
  calc
    _ ≤ (k.choose j : ℝ) * ((N : ℝ)^j / j.factorial) * (lambda0 / N)^j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hq) hP
    _ = (k.choose j : ℝ) * lambda0^j / j.factorial := by
      rw [div_pow]
      have hPow := (pow_pos hN' j).ne'
      field_simp [hPow, hFac.ne']

end JSP960.CodegreeAsymptotic
