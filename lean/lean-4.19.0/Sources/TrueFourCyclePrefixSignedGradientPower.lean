module

public import TrueFourCyclePrefixCenterPolynomial
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def nativeGradientA : ℝ := canonicalBFLGamma/2
def nativeGradientV : ℝ := canonicalBFLGamma/100000

private theorem gradient_guard_weighted_stripe (N w ζ b : ℝ) (hn1 : 1 ≤ N)
    (hw : 0 < w) (hζU : ζ ≤ w * N ^ (-canonicalBFLGamma))
    (hlargeExp : 3 * nativeGradientV - canonicalBFLGamma ≤ -b) :
    (N ^ nativeGradientV)^3 * ζ ≤ w * N ^ (-b) := by
  have hn0 : 0 < N := zero_lt_one.trans_le hn1
  refine (mul_le_mul_of_nonneg_left hζU (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have hMul : N ^ (nativeGradientV * (3 : ℕ)) * (w * N ^ (-canonicalBFLGamma)) =
      w * N ^ (3 * nativeGradientV - canonicalBFLGamma) := by
    rw [← mul_assoc, mul_comm _ w, mul_assoc, ← Real.rpow_add hn0]
    push_cast
    ring_nf
  rw [hMul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hlargeExp) hw.le

private theorem gradient_guard_error_sum (ζ w ρ x y : ℝ)
    (hz : ζ ≤ w * ρ) (hx : x ≤ ρ) (hy : y ≤ ρ) :
    ζ + 2 * x + y ≤ (w + 3) * ρ := by
  linarith only [hz, hx, hy]

private theorem gradient_guard_stripe_budget (a ζ w ρ : ℝ)
    (ha : a * ζ ≤ w * ρ) (hw : 0 ≤ w) (hr : 0 ≤ ρ) :
    1000 * a * ζ ≤ (1001 * w + 9) * ρ := by
  linarith only [ha, mul_nonneg hw hr, hr]

private theorem gradient_guard_shift_budget (w ρ x y : ℝ)
    (hxy : x ≤ y) (hy : y ≤ w * ρ) (hw : 0 ≤ w) (hr : 0 ≤ ρ) :
    2 * (4 * ρ) + x ≤ (1001 * w + 9) * ρ := by
  linarith only [hxy, hy, mul_nonneg hw hr, hr]

private def gradient_guard_W : ℝ := bflSignedWeight canonicalBFLM 1 0
private def gradient_guard_B : ℝ := 1001*gradient_guard_W+9
private def gradient_guard_E : ℝ := gradient_guard_W+3
private def gradient_guard_C : ℝ := 12^4*(3*gradient_guard_E+28*gradient_guard_B+16*gradient_guard_W)

private theorem gradient_guard_W_pos : 0 < gradient_guard_W := by
  unfold gradient_guard_W bflSignedWeight
  positivity

private theorem gradient_guard_B_pos : 0 < gradient_guard_B := by
  have hw := gradient_guard_W_pos
  unfold gradient_guard_B
  positivity

private theorem gradient_guard_E_pos : 0 < gradient_guard_E := by
  have hw := gradient_guard_W_pos
  unfold gradient_guard_E
  positivity

private theorem gradient_guard_C_pos : 0 < gradient_guard_C := by
  have hw := gradient_guard_W_pos
  have hB := gradient_guard_B_pos
  have hE := gradient_guard_E_pos
  unfold gradient_guard_C
  positivity

private theorem gradient_guard_radius_limit : Tendsto nativePrefixCenterRadius atTop (𝓝 0) := by
  have hb : 0 < terminalUniformDegreeExponent/2 :=
    div_pos terminalUniformDegreeExponent_pos (by norm_num)
  exact (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop

private theorem gradient_guard_radius_small (B E : ℝ) (hB : 0 < B) (hE : 0 < E) :
    ∀ᶠ n in atTop, nativePrefixCenterRadius n ≤ min (1/B) (min (1/E) (1/4)) := by
  exact gradient_guard_radius_limit.eventually (eventually_le_nhds
    (show 0 < min (1/B) (min (1/E) (1/4)) by positivity))

private theorem gradient_guard_a_pos : 0 < nativeGradientA := by
  norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]

private theorem gradient_guard_a_le : nativeGradientA/4 ≤ 2*sharedCutEta := by
  norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]

private theorem gradient_guard_v_pos : 0 < nativeGradientV := by
  norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]

private theorem gradient_guard_v_le : nativeGradientV ≤ canonicalBFLGamma/10000 := by
  norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]

private def gradient_guard_gradient_at (N : ℕ) : Prop :=
    ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r nativeGradientA i g →
      let p := sharedBFLp N i
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let R := degreeGateModelQ h 1
      let ε := ζ + 2*(N:ℝ)^(-canonicalBFLError) + 1/N
      ∀ (δ c : ℝ), 1000*((N:ℝ)^nativeGradientV)^3*ζ≤δ → δ≤1 → ε≤1 →
        0≤c → |c/R-p|≤δ*p → ∀ (base : Offer) (u w : Fin N),
      |signedGradient (signedCenter (nativePrefixGradientField N g base) c) u w| ≤
        12^4*√(N:ℝ)*(3*ε+28*δ+(14+2*p)/h)

private theorem gradient_guard_eventual_gradient : ∀ᶠ n : ℕ in atTop, gradient_guard_gradient_at n :=
  native_prefix_gradient_bound gradient_guard_a_pos gradient_guard_a_le gradient_guard_v_pos gradient_guard_v_le

private def gradient_guard_goal (C : ℝ) (n : ℕ) : Prop :=
      ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix n r nativeGradientA i g →
      ∀ c : ℝ, |c-nativeDegreeScale n/(n:ℝ)|≤
          4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
        ∀ base : Offer, ∀ u w : Fin n,
        |signedGradient (signedCenter (nativePrefixGradientField n g base) c) u w|≤
          C*√(n:ℝ)*nativePrefixCenterRadius n

private theorem gradient_guard_rescale (e B E w y N ρ : ℝ) (he : e ≤ E*ρ)
    (hy : y ≤ 16*(w*ρ)) :
    12^4*√N*(3*e+28*(B*ρ)+y) ≤ 12^4*(3*E+28*B+16*w)*√N*ρ := by
  have hRes : 3*e+28*(B*ρ)+y ≤ (3*E+28*B+16*w)*ρ := by
    calc
      _ ≤ 3*(E*ρ)+28*(B*ρ)+16*(w*ρ) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl) hy
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hRes (show 0≤(12:ℝ)^4*√N by positivity)).trans_eq (by ring)

set_option maxHeartbeats 4500000 in
private theorem gradient_guard_step (n : ℕ) (hN : 12 ≤ n)
    (hs : nativePrefixCenterRadius n ≤ min (1/gradient_guard_B) (min (1/gradient_guard_E) (1/4)))
    (hGrad : gradient_guard_gradient_at n) : gradient_guard_goal gradient_guard_C n := by
  unfold gradient_guard_goal
  intro r i g hg c hc base u z
  let w₀ := bflSignedWeight canonicalBFLM 1 0
  let B : ℝ := 1001*w₀+9
  let E : ℝ := w₀+3
  let C : ℝ := 12^4*(3*E+28*B+16*w₀)
  have hw : 0<w₀ := gradient_guard_W_pos
  have hB : 0<B := gradient_guard_B_pos
  have hE : 0<E := gradient_guard_E_pos
  have hV := gradient_guard_v_pos
  let b := terminalUniformDegreeExponent/2
  let N := (n:ℝ)
  let ρ := nativePrefixCenterRadius n
  let p := sharedBFLp n i
  let h := sharedBFLD n i
  let ζ := nativeDegreeMovingStripe n i
  let R := degreeGateModelQ h 1
  let ε := ζ+2*N^(-canonicalBFLError)+1/N
  have hSmall : ρ ≤ min (1/B) (min (1/E) (1/4)) := hs
  have hn1 : 1≤N := by
    as_aux_lemma =>
      dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<N := zero_lt_one.trans_le hn1
  have hrho0 : 0≤ρ := Real.rpow_nonneg hn0.le _
  have hi : i≤lowerCommonSteps n := hg.1.1.1.1
  obtain ⟨hh,_,hInv,hSqrt,hζU⟩ := native_moving_stripe_pointwise n hN i hi
  have hp : 0<p := native_degree_grid_p_pos hN hi
  have hp1 : p≤1 := by
    as_aux_lemma =>
      unfold p sharedBFLp bflNoiseDensity
      have hpC : (0:ℝ)<(n.choose 2:ℝ) := by
        exact_mod_cast Nat.choose_pos (show 2≤n by omega)
      apply (div_le_iff₀ hpC).2
      linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hlargeExp : 3*nativeGradientV-canonicalBFLGamma≤ -b := by
    as_aux_lemma =>
      norm_num [b,nativeGradientV,terminalUniformDegreeExponent,terminalUniformDegreeA,
        canonicalBFLGamma,canonicalBFLM]
  have hSmallExp : -canonicalBFLError≤ -b := by
    as_aux_lemma =>
      norm_num [b,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLError,
        canonicalBFLGamma,canonicalBFLM]
  have hb1 : (-1:ℝ)≤ -b := by
    as_aux_lemma =>
      norm_num [b,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hρL : 1/N≤ρ := by
    as_aux_lemma =>
      rw [one_div,←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hb1
  have hRhoGamma : N^(-canonicalBFLGamma)≤ρ :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by change -canonicalBFLGamma≤ -b; linarith only [hlargeExp,hV])
  have hζR : ζ≤w₀*ρ := hζU.trans (mul_le_mul_of_nonneg_left hRhoGamma hw.le)
  have hInvR : 1/h≤w₀*ρ := (hInv.trans hSqrt).trans hζR
  have hXa : (N^nativeGradientV)^3*ζ≤w₀*ρ :=
    gradient_guard_weighted_stripe N w₀ ζ b hn1 hw hζU hlargeExp
  have hεU : ε≤E*ρ := by
    have hE' := Real.rpow_le_rpow_of_exponent_le hn1 hSmallExp
    change N^(-canonicalBFLError)≤ρ at hE'
    exact gradient_guard_error_sum ζ w₀ ρ (N^(-canonicalBFLError)) (1/N) hζR hE' hρL
  have hB1 : B*ρ≤1 := (le_div_iff₀ hB).mp (hSmall.trans (min_le_left _ _)) |> fun H=>by
    simpa only [mul_comm] using H
  have hE1 : E*ρ≤1 := (le_div_iff₀ hE).mp
    ((hSmall.trans (min_le_right _ _)).trans (min_le_left _ _)) |> fun H=>by
      simpa only [mul_comm] using H
  have hFour : 4*ρ≤1 := by
    have H := (hSmall.trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [H]
  have hc0 : 0≤c := by
    have hNat : 0≤nativeDegreeScale n/N := by unfold nativeDegreeScale; positivity
    nlinarith only [(abs_le.mp hc).1,mul_le_of_le_one_left hNat hFour]
  have hShift := native_center_relative_shift_of_nominal hn0 hp hh (show h=N*p^2 by rfl)
    (show 0≤4*ρ by positivity) hc
  have hInv' : 1/(2*h)≤1/h := by
    apply div_le_div_of_nonneg_left (by norm_num) (zero_lt_one.trans_le hh)
    exact le_mul_of_one_le_left (zero_lt_one.trans_le hh).le (by norm_num)
  change |c/R-p|≤(2*(4*ρ)+1/(2*h))*p at hShift
  have hδ : 1000*(N^nativeGradientV)^3*ζ≤B*ρ :=
    gradient_guard_stripe_budget ((N^nativeGradientV)^3) ζ w₀ ρ hXa hw.le hrho0
  have hShift' : |c/R-p|≤(B*ρ)*p :=
    hShift.trans (mul_le_mul_of_nonneg_right
      (gradient_guard_shift_budget w₀ ρ (1/(2*h)) (1/h) hInv' hInvR hw.le hrho0) hp.le)
  refine (hGrad r i g hg (B*ρ) c hδ hB1 (hεU.trans hE1) hc0 hShift' base u z).trans ?_
  change 12^4*√N*(3*ε+28*(B*ρ)+(14+2*p)/h)≤C*√N*ρ
  have hPow : (14+2*p)/h≤16*(w₀*ρ) := by
    rw [div_eq_mul_inv]
    have H := mul_le_mul_of_nonneg_right (show 14+2*p≤16 by linarith only [hp1])
      (inv_nonneg.mpr (zero_lt_one.trans_le hh).le)
    have I : h⁻¹≤w₀*ρ := by simpa only [one_div] using hInvR
    exact H.trans (mul_le_mul_of_nonneg_left I (by norm_num : (0:ℝ)≤16))
  exact gradient_guard_rescale ε B E w₀ ((14+2*p)/h) N ρ hεU hPow

-- Abstract both the filter argument and the existential witness. The numerical
-- value of the bound is irrelevant when combining the three eventual facts.
private theorem gradient_guard_lift (P Q : ℕ → Prop) (R : ℝ → ℕ → Prop)
    (c : ℝ) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, P n) (hQ : ∀ᶠ n in atTop, Q n)
    (step : ∀ n, 12 ≤ n → Q n → P n → R c n) :
    ∃ C>0, ∀ᶠ n in atTop, R C n := by
  refine ⟨c,hc,?_⟩
  filter_upwards [hP,hQ,eventually_ge_atTop (12:ℕ)] with n hp hq hn
  exact step n hn hq hp

private theorem gradient_guard_small_at_top :
    ∀ᶠ n : ℕ in atTop, nativePrefixCenterRadius n ≤ min (1/gradient_guard_B) (min (1/gradient_guard_E) (1/4)) :=
  gradient_guard_radius_small gradient_guard_B gradient_guard_E gradient_guard_B_pos gradient_guard_E_pos

set_option maxHeartbeats 2200000 in
theorem native_gradient_guard_power :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix n r nativeGradientA i g →
      ∀ c : ℝ, |c-nativeDegreeScale n/(n:ℝ)|≤
          4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
        ∀ base : Offer, ∀ u w : Fin n,
        |signedGradient (signedCenter (nativePrefixGradientField n g base) c) u w|≤
          C*√(n:ℝ)*nativePrefixCenterRadius n := by
  exact gradient_guard_lift gradient_guard_gradient_at
    (fun n => nativePrefixCenterRadius n ≤ min (1/gradient_guard_B) (min (1/gradient_guard_E) (1/4)))
    gradient_guard_goal gradient_guard_C gradient_guard_C_pos gradient_guard_eventual_gradient
    gradient_guard_small_at_top gradient_guard_step

#print axioms native_gradient_guard_power
end
end JSP960.TrueFourCycle
