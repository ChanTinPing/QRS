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

set_option maxHeartbeats 2200000 in
theorem native_gradient_guard_power :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix n r nativeGradientA i g →
      ∀ c : ℝ, |c-nativeDegreeScale n/(n:ℝ)|≤
          4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
        ∀ base : Offer, ∀ u w : Fin n,
        |signedGradient (signedCenter (nativePrefixGradientField n g base) c) u w|≤
          C*√(n:ℝ)*nativePrefixCenterRadius n := by
  let w₀ := bflSignedWeight canonicalBFLM 1 0
  let B : ℝ := 1001*w₀+9
  let E : ℝ := w₀+3
  let C : ℝ := 12^4*(3*E+28*B+16*w₀)
  have hw : 0<w₀ := by unfold w₀ bflSignedWeight; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hE : 0<E := by dsimp [E]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hA : 0<nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have hAε : nativeGradientA/4≤2*sharedCutEta := by
    norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hV : 0<nativeGradientV := by norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  have hVε : nativeGradientV≤canonicalBFLGamma/10000 := by
    norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  let b := terminalUniformDegreeExponent/2
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hrho : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop
  have hSmall := hrho.eventually (eventually_le_nhds (show 0<min (1/B) (min (1/E) (1/4)) by positivity))
  refine ⟨C,hC,?_⟩
  filter_upwards [native_prefix_gradient_bound hA hAε hV hVε,hSmall,eventually_ge_atTop (12:ℕ)]
    with n hGrad hSmall hN
  intro r i g hg c hc base u z
  let N := (n:ℝ)
  let ρ := nativePrefixCenterRadius n
  let p := sharedBFLp n i
  let h := sharedBFLD n i
  let ζ := nativeDegreeMovingStripe n i
  let R := degreeGateModelQ h 1
  let ε := ζ+2*N^(-canonicalBFLError)+1/N
  have hn1 : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<N := by linarith
  have hrho0 : 0≤ρ := Real.rpow_nonneg hn0.le _
  have hi : i≤lowerCommonSteps n := hg.1.1.1.1
  obtain ⟨hh,_,hInv,hSqrt,hζU⟩ := native_moving_stripe_pointwise n hN i hi
  have hp : 0<p := native_degree_grid_p_pos hN hi
  have hp1 : p≤1 := by
    unfold p sharedBFLp bflNoiseDensity
    have hpC : (0:ℝ)<(n.choose 2:ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2≤n by omega)
    apply (div_le_iff₀ hpC).2
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hlargeExp : 3*nativeGradientV-canonicalBFLGamma≤ -b := by
    norm_num [b,nativeGradientV,terminalUniformDegreeExponent,terminalUniformDegreeA,
      canonicalBFLGamma,canonicalBFLM]
  have hSmallExp : -canonicalBFLError≤ -b := by
    norm_num [b,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLError,
      canonicalBFLGamma,canonicalBFLM]
  have hb1 : (-1:ℝ)≤ -b := by
    norm_num [b,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hρL : 1/N≤ρ := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hb1
  have hRhoGamma : N^(-canonicalBFLGamma)≤ρ :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by change -canonicalBFLGamma≤ -b; linarith only [hlargeExp,hV])
  have hζR : ζ≤w₀*ρ := hζU.trans (mul_le_mul_of_nonneg_left hRhoGamma hw.le)
  have hInvR : 1/h≤w₀*ρ := (hInv.trans hSqrt).trans hζR
  have hXa : (N^nativeGradientV)^3*ζ≤w₀*ρ := by
    refine (mul_le_mul_of_nonneg_left hζU (by positivity)).trans ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    have hMul : N^(nativeGradientV*(3:ℕ))*(w₀*N^(-canonicalBFLGamma)) =
        w₀*N^(3*nativeGradientV-canonicalBFLGamma) := by
      rw [←mul_assoc,mul_comm _ w₀,mul_assoc,←Real.rpow_add hn0]
      push_cast
      ring_nf
    rw [hMul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hlargeExp) hw.le
  have hεU : ε≤E*ρ := by
    have hE' := Real.rpow_le_rpow_of_exponent_le hn1 hSmallExp
    change N^(-canonicalBFLError)≤ρ at hE'
    dsimp [ε,E]
    linarith only [hζR,hE',hρL]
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
    linarith
  change |c/R-p|≤(2*(4*ρ)+1/(2*h))*p at hShift
  have hδ : 1000*(N^nativeGradientV)^3*ζ≤B*ρ := by
    dsimp [B]
    nlinarith only [hXa,mul_nonneg hw.le hrho0,hrho0]
  have hShift' : |c/R-p|≤(B*ρ)*p := by
    refine hShift.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    dsimp [B]
    nlinarith only [hInv',hInvR,mul_nonneg hw.le hrho0,hrho0]
  refine (hGrad r i g hg (B*ρ) c hδ hB1 (hεU.trans hE1) hc0 hShift' base u z).trans ?_
  change 12^4*√N*(3*ε+28*(B*ρ)+(14+2*p)/h)≤C*√N*ρ
  have hPow : (14+2*p)/h≤16*(w₀*ρ) := by
    rw [div_eq_mul_inv]
    have H := mul_le_mul_of_nonneg_right (show 14+2*p≤16 by linarith)
      (inv_nonneg.mpr (zero_lt_one.trans_le hh).le)
    have I : h⁻¹≤w₀*ρ := by simpa only [one_div] using hInvR
    exact H.trans (mul_le_mul_of_nonneg_left I (by norm_num : (0:ℝ)≤16))
  have hRes : 3*ε+28*(B*ρ)+(14+2*p)/h ≤ (3*E+28*B+16*w₀)*ρ := by
    calc
      _ ≤ 3*(E*ρ)+28*(B*ρ)+16*(w₀*ρ) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hεU (by norm_num)) le_rfl) hPow
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hRes (show 0≤(12:ℝ)^4*√N by positivity)).trans_eq (by
    unfold C; ring)

#print axioms native_gradient_guard_power
end
end JSP960.TrueFourCycle
