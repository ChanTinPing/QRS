module

public import CodegreeMomentAssembly
@[expose] public section

/-! # The maximum codegree limit uses an aggregate first moment

The normalization of the two-book upper moment is identical to the
normalization in CodegreeMomentAssembly. Its small-rate lemmas are
private there, so their proofs are repeated verbatim here. The
extra generality is entirely in the lower-moment input.
-/
namespace JSP960.BookSingleSurvival.AggregateAsymptotic
open Filter Topology
open JSP960.CodegreeAsymptotic JSP960.CodegreeMomentAssembly JSP960.CodegreeDistinctOverlap
open scoped BigOperators Topology
noncomputable section

private theorem bookMass_positive {lambda0 : ℝ} (hl : 0 < lambda0) {n : ℕ} (hn : 0 < n)
    (k : ℕ → ℕ) : 0 < bookMass lambda0 k n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (k n).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold bookMass
  positivity

private theorem mass_eq_exact_bookMass {p lambda0 : ℝ} {n : ℕ} (k : ℕ → ℕ)
    (h : p^2 = lambda0/n) :
    mass n (k n) p = exactBookMass lambda0 k n := by
  rw [mass, exactBookMass, pow_mul p 2, h]

private theorem tip_threshold_size {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ tipCount c n ∧ 2*(tipCount c n+1) ≤ n ∧
      a*(2*(tipCount c n : ℝ))^2 ≤ Real.sqrt n := by
  have hh := tipCount_mul_log_div_log hc
  have hK := hh.eventually (Ioi_mem_nhds hc)
  have oneRate : Tendsto (fun n : ℕ => Real.log (1 : ℝ)/Real.log (n : ℝ)) atTop (𝓝 0) := by
    simp
  have hZero :
      Tendsto (fun n : ℕ => (tipCount c n : ℝ)^4/n) atTop (𝓝 0) := by
    simpa using (distinct_anchor_budget_vanishes hc (fun _ => 1)
      (Filter.Eventually.of_forall (fun _ => by norm_num)) oneRate)
  have h1 := hZero.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  have h2 := (hZero.const_mul (16*a^2)).eventually
    (Iio_mem_nhds (show (16*a^2)*0 < (1 : ℝ) by norm_num))
  filter_upwards [hK, h1, h2, eventually_gt_atTop (0 : ℕ)] with n ht hA hB hn
  have hK' : 2 ≤ tipCount c n := by
    by_contra hh
    have he : tipCount c n = 0 ∨ tipCount c n = 1 := by omega
    change 0 < (tipCount c n : ℝ)*Real.log (tipCount c n : ℝ)/Real.log (n : ℝ) at ht
    rcases he with h|h <;> simp [h] at ht
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hK2 : (2 : ℝ) ≤ tipCount c n := by exact_mod_cast hK'
  have hPow : (tipCount c n : ℝ)^4 < n := by simpa using (div_lt_iff₀ hN).1 hA
  have hBl : (16*a^2)*((tipCount c n : ℝ)^4/n) < 1 := hB
  have hSq : (a*(2*(tipCount c n : ℝ))^2)^2 ≤ n := by
    have hMul : (16*a^2)*(tipCount c n : ℝ)^4 < (n : ℝ) := by
      rw [← mul_div_assoc] at hBl
      simpa using (div_lt_iff₀ hN).1 hBl
    calc
      _ = (16*a^2)*(tipCount c n : ℝ)^4 := by ring
      _ ≤ _ := hMul.le
  refine ⟨hK', ?_, (Real.le_sqrt (by positivity) hN.le).2 hSq⟩
  have hS : (2 : ℝ)*((tipCount c n : ℝ)+1) ≤ (n : ℝ) := by
    have hSq1 : (tipCount c n : ℝ)^2 ≥ 2*(tipCount c n : ℝ) := by nlinarith
    have hSq2 : (tipCount c n : ℝ)^4 ≥ (tipCount c n : ℝ)^2+2 := by nlinarith
    linarith
  exact_mod_cast hS

private theorem log_scale_constant {f : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hPos : ∀ᶠ n in atTop, 0 < f n)
    (hRate : Tendsto (fun n : ℕ => Real.log (f n)/Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (C * f n)/Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hnLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => Real.log C / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hnLog).const_mul (Real.log C)
  have hs : Tendsto (fun n : ℕ => Real.log C / Real.log (n : ℝ) +
      Real.log (f n) / Real.log (n : ℝ)) atTop (𝓝 0) := by simpa using ht.add hRate
  refine hs.congr' ?_
  filter_upwards [hPos] with n hn
  rw [Real.log_mul hC.ne' hn.ne', add_div]

/-- Lower threshold at every fixed c<2 from an aggregate first-moment
lower bound, without per-book uniform lower probabilities. The
relative survival package at lowerErr=1 supplies just the two actual
upper estimates: its single-book lower field is tautological. -/
theorem lower_threshold_of_aggregate_first
    {W : ℕ → Type*} {V : ℕ → Type} [∀ n, DecidableEq (V n)]
    {c lambda0 a : ℝ} (hc : 0 < c) (hc2 : c < 2) (hl : 0 < lambda0)
    (ha : 1 ≤ a)
    (D : ∀ n, OutcomeLaw (W n)) (U : ∀ n, Finset (V n))
    (hCard : ∀ n, (U n).card = n)
    (hit : ∀ n, W n → Book (V n) → Bool)
    (p lowerErr sepErr mult : ℕ → ℝ)
    (hP : ∀ᶠ n in atTop, 0 < p n ∧ (p n)^2 = lambda0/n ∧ (p n)⁻¹ ≤ a*Real.sqrt n)
    (hSep : ∀ᶠ n in atTop, 0 ≤ sepErr n)
    (hMult : ∀ᶠ n in atTop, 0 < mult n)
    (hLowRate : Tendsto lowerErr atTop (𝓝 0))
    (hSepRate : Tendsto sepErr atTop (𝓝 0))
    (hMultRate : Tendsto (fun n : ℕ => Real.log (mult n)/Real.log (n : ℝ)) atTop (𝓝 0))
    (hAggregate : ∀ᶠ n in atTop,
      (1-lowerErr n)*mass (U n).card (tipCount c n) (p n) ≤
        first (D n) (allSecondBooks (U n) (tipCount c n)) (hit n))
    (hSurvival : ∀ᶠ n in atTop,
      RelativeBookSurvival (D n) (U n) (tipCount c n) (hit n)
        (p n) 1 (sepErr n) (mult n)) :
    Tendsto (fun n => hitProb (D n) (allSecondBooks (U n) (tipCount c n)) (hit n))
      atTop (𝓝 1) := by
  let K := tipCount c
  let mu := bookMass lambda0 K
  let exactMu := exactBookMass lambda0 K
  let r : ℕ → ℝ := fun n => exactMu n / mu n
  let low : ℕ → ℝ := fun n => 1 - (1-lowerErr n)*r n
  let sep : ℕ → ℝ := fun n => |(1+sepErr n)*(r n)^2 - 1|
  let L : ℕ → ℝ := fun n => 4*mult n
  let F : ℕ → ℝ := fun n => first (D n) (allSecondBooks (U n) (K n)) (hit n)
  let H : ℕ → ℝ := fun n => second (D n) (allSecondBooks (U n) (K n)) (hit n)
  let Q : ℕ → ℝ := fun n => hitProb (D n) (allSecondBooks (U n) (K n)) (hit n)
  have hr : Tendsto r atTop (𝓝 1) := exactBookMass_relative hc hl
  have hLT : Tendsto low atTop (𝓝 0) := by
    simpa [low] using ((hLowRate.const_sub (1 : ℝ)).mul hr).const_sub (1 : ℝ)
  have hST : Tendsto sep atTop (𝓝 0) := by
    simpa [sep] using (((hSepRate.const_add (1 : ℝ)).mul (hr.pow 2)).sub_const (1 : ℝ)).abs
  have hLN : ∀ᶠ n in atTop, 0 < L n := hMult.mono fun n hn => mul_pos (by norm_num) hn
  have hLR : Tendsto (fun n : ℕ => Real.log (L n)/Real.log (n : ℝ)) atTop (𝓝 0) :=
    log_scale_constant (by norm_num) hMult hMultRate
  have hMuPos : ∀ᶠ n in atTop, 0 < mu n :=
    (eventually_gt_atTop (0 : ℕ)).mono fun n hn => bookMass_positive hl hn K
  have hREq : ∀ᶠ n in atTop, exactMu n = r n * mu n :=
    hMuPos.mono (fun n hn => (div_mul_cancel₀ _ hn.ne').symm)
  have hFinEq : ∀ᶠ n in atTop, mass (U n).card (K n) (p n) = exactMu n := by
    filter_upwards [hP] with n hp
    rw [hCard]
    exact mass_eq_exact_bookMass K hp.2.1
  have hFirst : ∀ᶠ n in atTop, (1-low n)*mu n ≤ F n := by
    filter_upwards [hAggregate, hREq, hFinEq] with n hFirst hrN hf
    rw [hf, hrN] at hFirst
    calc
      _ = (1-lowerErr n)*(r n*mu n) := by dsimp [low]; ring
      _ ≤ _ := hFirst
  have hRUp := hr.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have hRLow := hr.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  let C := 2*Real.sqrt lambda0
  have hSecond : ∀ᶠ n in atTop,
      H n ≤ (1 + (sep n + (13312*a^4*Real.exp 1) *
        (L n * (K n : ℝ)^4/n) + L n * Real.exp (C*Real.sqrt (K n : ℝ)) / mu n)) *
        (mu n)^2 := by
    filter_upwards [tip_threshold_size hc ha, hP, hSep, hMult, hSurvival, hFinEq, hREq,
        hRUp, hRLow, hMuPos, eventually_gt_atTop (0 : ℕ)] with
        n hk hp hs hm hv hf he hu hrl hmu hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hu' : r n < 2 := hu
    have hrl' : 0 < r n := hrl
    have hInv : (p n)⁻¹ ≤ a*Real.sqrt (U n).card := by rw [hCard]; exact hp.2.2
    have hSize : 2*(K n+1) ≤ (U n).card := by rw [hCard]; exact hk.2.1
    have hSparse : a*(2*(K n : ℝ))^2 ≤ Real.sqrt (U n).card := by rw [hCard]; exact hk.2.2
    have hCal : ((U n).card : ℝ)*(p n)^2 ≤ lambda0 := by
      rw [hCard, hp.2.1]
      field_simp [hn'.ne']
      exact le_rfl
    have hSplit := (book_moments_from_relative_survival (D n) (U n) (K n) (hit n)
      hp.1 hs hm.le ha hInv hk.1 hSize hSparse hCal hv).2
    rw [hf, he, hCard] at hSplit
    have hRoot :
        2*Real.sqrt (lambda0*(K n : ℝ)) = C*Real.sqrt (K n : ℝ) := by
      rw [Real.sqrt_mul hl.le, mul_assoc]
    rw [hRoot] at hSplit
    let E := Real.exp (C*Real.sqrt (K n : ℝ))
    let d := distinctCost n (K n) a
    have hD : 0 ≤ d := by dsimp [d, distinctCost]; positivity
    have hSepn : (1+sepErr n)*(r n)^2 ≤ 1+sep n := by
      dsimp [sep]
      linarith [le_abs_self ((1+sepErr n)*(r n)^2-1)]
    have hR2 : (r n)^2 ≤ 4 := by nlinarith
    have hDR : mult n*d*(r n)^2 ≤ L n*d := by
      calc
        _ ≤ mult n*d*4 := mul_le_mul_of_nonneg_left hR2 (mul_nonneg hm.le hD)
        _ = _ := by dsimp [L]; ring
    have hLR : mult n*r n ≤ L n := by
      dsimp [L]
      rw [mul_comm (4 : ℝ) (mult n)]
      apply mul_le_mul_of_nonneg_left _ hm.le
      linarith
    calc
      H n ≤ (1+sepErr n+mult n*d)*(r n*mu n)^2 + mult n*(r n*mu n)*E := hSplit
      _ = ((1+sepErr n)*(r n)^2+mult n*d*(r n)^2)*(mu n)^2 +
          (mult n*r n)*mu n*E := by ring
      _ ≤ (1+sep n+L n*d)*(mu n)^2 + L n*mu n*E := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (add_le_add hSepn hDR) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLR hmu.le)
            (Real.exp_nonneg _))
      _ = _ := by dsimp [d, distinctCost, E]; field_simp [hmu.ne'] ; ring
  exact lower_probability_tendsto_one_of_book_moments hc hc2 hl C
    (show 0 ≤ (13312*a^4*Real.exp 1) by positivity) L F H Q low sep
    hLN hLR hLT hST (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall fun n => hitProb_mem_Icc (D n) _ _)
    hFirst hSecond (Filter.Eventually.of_forall fun n => second_moment_hit (D n) _ _)


end
end JSP960.BookSingleSurvival.AggregateAsymptotic

