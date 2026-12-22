module

public import TrueFourCycleSameMOrdinaryThickNumbers
public import TrueFourCycleSameMOrdinaryThickGuard
public import TerminalDegreeNativeMovingStripeFeasible
public import TrueFourCyclePrefixSignedGradientCavity
@[expose] public section

/-! Source-only natural nominal calibration of the actual independent
private field on the same live physical support as the thick initial
host. The moving-stripe polynomial slack is exposed. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Classical Topology BigOperators
noncomputable section

def ordinaryNominalCenter (n : ℕ) : ℝ := nativeDegreeScale n/(n:ℝ)

def ordinaryPrivateCalibrationLoss (n : ℕ) (v : ℝ) : ℝ :=
  1000*bflSignedWeight canonicalBFLM 1 0*
    (n:ℝ)^(3*v+1/(canonicalBFLM:ℝ)-canonicalBFLGamma)+1

theorem ordinary_native_model_Q_sqrt (h : ℝ) (hh : 0<h) :
    degreeGateModelQ h 1=(√(1+2*h))⁻¹ := by
  have hp : 0<1+2*h := by linarith
  unfold degreeGateModelQ
  rw [mul_one,Real.sqrt_eq_rpow,←Real.rpow_neg hp.le,Real.rpow_def_of_pos hp]
  congr 1
  ring

theorem ordinary_model_relative_inverse (h : ℝ) (hh : 0<h) :
    let R := (√(2*h))⁻¹
    0<R ∧ 0≤degreeGateModelQ h 1/R ∧ degreeGateModelQ h 1/R≤1 ∧
      |degreeGateModelQ h 1/R-1|≤1/(2*h) := by
  intro R
  have h2 : 0<2*h := by positivity
  have hS : 0<√(2*h) := Real.sqrt_pos.mpr h2
  have hQ : 0<√(1+2*h) := Real.sqrt_pos.mpr (by linarith)
  have hR : 0<R := inv_pos.mpr hS
  have hA : 0≤1/(2*h) := by positivity
  have hAS : 0<√(1+1/(2*h)) := Real.sqrt_pos.mpr (by linarith)
  have hEq : √(1+2*h)=√(2*h)*√(1+1/(2*h)) := by
    rw [←Real.sqrt_mul h2.le]
    congr 1
    field_simp [h2.ne',hh.ne']
    ring
  have hRatio : degreeGateModelQ h 1/R=(√(1+1/(2*h)))⁻¹ := by
    rw [ordinary_native_model_Q_sqrt h hh,hEq]
    unfold R
    field_simp [hS.ne',hAS.ne']
  have hB : 1≤√(1+1/(2*h)) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa only [one_pow] using le_add_of_nonneg_right hA)
  have hUp : √(1+1/(2*h))≤1+1/(2*h) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith,?_⟩
    nlinarith only [hA,sq_nonneg (1/(2*h))]
  have hu : (√(1+1/(2*h)))⁻¹≤1 := inv_le_one_of_one_le₀ hB
  have hl : 1-1/(2*h)≤(1+1/(2*h))⁻¹ := by
    have H : (1-1/(2*h))*(1+1/(2*h))≤1 := by nlinarith only [sq_nonneg (1/(2*h))]
    rw [←one_div]
    exact (le_div_iff₀ (show 0<1+1/(2*h) by linarith)).mpr H
  refine ⟨hR,?_,?_,?_⟩
  · rw [hRatio]
    positivity
  · rwa [hRatio]
  · rw [hRatio,abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith only [hl.trans (inv_anti₀ hAS hUp)]

theorem ordinary_nominal_ratio (n i : ℕ) (hn : 0<n) (hp : 0<sharedBFLp n i) :
    ordinaryNominalCenter n/sharedBFLp n i=(√(2*sharedBFLD n i))⁻¹ := by
  have hN : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hX : 0<√((n:ℝ)/2) := Real.sqrt_pos.mpr (by positivity)
  have hX2 : (√((n:ℝ)/2))^2=(n:ℝ)/2 := Real.sq_sqrt (by positivity)
  have hEq : √(2*sharedBFLD n i)=2*√((n:ℝ)/2)*sharedBFLp n i := by
    have H : 2*sharedBFLD n i=(2*√((n:ℝ)/2)*sharedBFLp n i)^2 := by
      rw [mul_pow,mul_pow,hX2,sharedBFLD]
      ring
    rw [H,Real.sqrt_sq (by positivity)]
  rw [hEq]
  unfold ordinaryNominalCenter nativeDegreeScale
  generalize Real.sqrt ((n:ℝ)/2) = x at hX hX2 ⊢
  field_simp [hN.ne',hp.ne',hX.ne']
  nlinarith only [hX2,congrArg (fun y=>y*sharedBFLp n i) hX2]

set_option maxHeartbeats 1100000 in
theorem eventually_ordinary_private_supported_calibration {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r i : ℕ,∀ G,degreeGateStrongPrefix n r a i G →
      ∀ base : Offer,
        let p := sharedBFLp n i
        let h := sharedBFLD n i
        let R := ordinaryNominalCenter n/p
        let E (u w : Fin n) := nativePrefixGradientField n G base u w/R-prefixAdjacency G u w
        0<R ∧ R^4≤(h^2)⁻¹ ∧
        (∀ u w,|E u w|≤(ordinaryPrivateCalibrationLoss n v/√h)*prefixAdjacency G u w) := by
  filter_upwards [prefix_root_pay_uniform_of_native_guard ha ha' hv hv',
    eventually_ge_atTop (12:ℕ)] with n hRoot hn
  intro r i G hg base p h R E
  have hI : i≤lowerCommonSteps n := hg.1.1.1.1
  have hn0 : 0<n := by omega
  have hN : (0:ℝ)<n := by exact_mod_cast hn0
  have hp : 0<p := native_degree_grid_p_pos hn hI
  have hh : 1≤h := (native_moving_stripe_pointwise n hn i hI).1
  have hh' : 0<h := zero_lt_one.trans_le hh
  have hR : R=(√(2*h))⁻¹ := ordinary_nominal_ratio n i hn0 hp
  have H := ordinary_model_relative_inverse h hh'
  dsimp only at H
  rw [←hR] at H
  obtain ⟨hPos,_,hQ1,hDev⟩ := H
  have hR4 : R^4≤(h^2)⁻¹ := by
    rw [hR,inv_pow,show √(2*h)^4=(2*h)^2 by
      rw [show √(2*h)^4=(√(2*h)^2)^2 by ring,Real.sq_sqrt (by positivity)]]
    exact inv_anti₀ (sq_pos_of_pos hh') (by nlinarith only [sq_nonneg h])
  let ζ := nativeDegreeMovingStripe n i
  let X := (n:ℝ)^v
  let W := bflSignedWeight canonicalBFLM 1 0
  let P := ordinaryPrivateCalibrationLoss n v
  let q := degreeGateModelQ h 1
  have hζ : 0≤ζ := (by positivity : 0≤1/√h).trans (native_moving_stripe_pointwise n hn i hI).2.2.2.1
  have hBound : 1000*X^3*ζ+1/(2*h)≤P/√h := by
    have hZ : ζ=W*((n:ℝ)^(1/(canonicalBFLM:ℝ)-canonicalBFLGamma)/√h) := by
      unfold ζ nativeDegreeMovingStripe
      rw [degree_gate_moving_stripe_factor n canonicalBFLM i canonicalBFLGamma (by omega) hp]
    have hPower : X^3=(n:ℝ)^(3*v) := by
      unfold X
      rw [←Real.rpow_mul_natCast hN.le]
      congr 1
      push_cast
      ring
    have hMain : 1000*X^3*ζ=(P-1)/√h := by
      unfold P ordinaryPrivateCalibrationLoss
      rw [hPower,hZ,show 3*v+1/(canonicalBFLM:ℝ)-canonicalBFLGamma =
        3*v+(1/(canonicalBFLM:ℝ)-canonicalBFLGamma) by ring,Real.rpow_add hN]
      unfold W
      ring
    have hInv' : 1/(2*h)≤1/√h := by
      exact (div_le_div_of_nonneg_left zero_le_one hh' (show h ≤ 2*h by linarith)).trans
        (native_moving_stripe_pointwise n hn i hI).2.2.1
    rw [hMain]
    exact (add_le_add_right hInv' _).trans_eq (by ring)
  refine ⟨hPos,hR4,?_⟩
  intro u w
  by_cases hEq : u=w
  · subst w
    simp [E,nativePrefixGradientField,prefixAdjacency]
  · by_cases he : canonicalEdge u.val w.val∈G
    · have hr := hRoot r i G hg base (canonicalEdge u.val w.val) (List.mem_toFinset.mpr he)
      have hf : |nativePrefixGradientField n G base u w-q|≤q*(1000*X^3*ζ) := by
        simpa only [nativePrefixGradientField,ite_eq_right hEq] using hr
      have hA : prefixAdjacency G u w=1 := by simp [prefixAdjacency,hEq,he]
      unfold E
      rw [hA,mul_one]
      rw [show nativePrefixGradientField n G base u w/R-1 =
        (nativePrefixGradientField n G base u w-q)/R+(q/R-1) by ring]
      refine (abs_add_le _ _).trans ((add_le_add ?_ hDev).trans hBound)
      rw [abs_div,abs_of_pos hPos]
      have hf' := div_le_div_of_nonneg_right hf hPos.le
      refine hf'.trans ?_
      rw [show q*(1000*X^3*ζ)/R=(q/R)*(1000*X^3*ζ) by ring]
      exact mul_le_of_le_one_left (by positivity) hQ1
    · simp [E,prefixAdjacency,hEq,he,ordinary_native_private_vanish n base G u w he]

#print axioms ordinary_model_relative_inverse
#print axioms eventually_ordinary_private_supported_calibration
end
end JSP960.TrueFourCycle
