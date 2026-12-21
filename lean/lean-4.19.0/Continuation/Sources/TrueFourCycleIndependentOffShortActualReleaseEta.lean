module

public import TrueFourCycleIndependentOffShortActualReleaseRelaxationScalar
public import TrueFourCycleIndependentOffNativeRetainedNumeric
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalTerminalLaw
open scoped Topology
noncomputable section

def offShortReleaseStripe (N i : ℕ) : ℝ :=
  bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i

def offShortReleaseRelativeEta (N i : ℕ) : ℝ :=
  10000*(Real.exp 1)^2*((N:ℝ)^offShortReleaseV)^4*offShortReleaseStripe N i

/-- The all-dial cavity calibration supplies the exact marked-length
relative error used by the first debt. The same ζ is used in the
finite-host depth choice; no per-dial or per-root depth is selected. -/
theorem off_short_release_actual_eta (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    let h := sharedBFLD N i
    let S := degreeGateNormHorizon h
    let X := (N:ℝ)^offShortReleaseV
    let ζ := offShortReleaseStripe N i
    let E := degreeGateCavityError h S (1000*X^3*ζ) ζ 2 X
    let ρ := 8*S/h
    let δ := (1+6*ρ)*Real.exp E-1+ζ
    let η := offShortReleaseRelativeEta N i
    0≤δ ∧ δ≤1/2 ∧ 0≤η ∧ η≤1 ∧
      (∀ u≤offShortReleaseCutoff L N+1,
        Real.exp (2*((1+2*u:ℕ):ℝ)*δ)-1+2*(ρ+ζ)≤η) := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  let W := bflSignedWeight offDeepM 1 0
  have hW : 0≤W := by unfold W bflSignedWeight; positivity
  have hGap : 0<offDeepGamma-4*offShortReleaseV := by linarith
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLim := ((tendsto_rpow_neg_atTop hGap).comp hCast).const_mul (20000*(Real.exp 1)^2*W)
  rw [mul_zero] at hLim
  filter_upwards [off_fresh_short_deep_gradient_parameters hv hv5,off_short_release_cutoff_scalar L,
    hLim.eventually_le_const (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (12:ℕ)]
    with N hNum hCut hSmallN hN
  intro i hi h S X ζ E ρ δ η
  have hi' : i≤actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  obtain ⟨hX,hSX,hh,hInv,hζ1,_,hSmall⟩ := hNum i hi'
  change 1≤X at hX
  change S≤X at hSX
  change 1≤h at hh
  change 1/h≤ζ at hInv
  have hX0 : 0≤X := zero_le_one.trans hX
  have hh' : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh').le
  have hζ : 0≤ζ := (div_nonneg (by norm_num) hh'.le).trans hInv
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hZ : ζ≤W*(N:ℝ)^(-offDeepGamma) :=
    mul_le_mul_of_nonneg_left (portableBFL_zeta_bound (γ:=offDeepGamma) hN hi'
      (by norm_num [offDeepEta]) (by norm_num [offDeepEta]) (by norm_num [offDeepEta,offDeepM])).2 hW
  have hStrong : 20000*(Real.exp 1)^2*X^4*ζ≤1 := by
    refine (mul_le_mul_of_nonneg_left hZ (by positivity)).trans ?_
    have hPow : X^4*(N:ℝ)^(-offDeepGamma)=(N:ℝ)^(-(offDeepGamma-4*offShortReleaseV)) := by
      unfold X
      rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_add hN0]
      congr 1
      push_cast
      ring
    calc
      _ = (20000*(Real.exp 1)^2*W)*(X^4*(N:ℝ)^(-offDeepGamma)) := by ring
      _ ≤ _ := by rw [hPow]; exact hSmallN
  obtain ⟨_,hr,hE,_⟩ := off_fresh_fixed_dial_numeric_cavity h S ζ X X ζ
    hh' hS hζ (by positivity) hX hSX le_rfl le_rfl hInv hSmall
  have hρ : 0≤ρ := div_nonneg (mul_nonneg (by norm_num) hS) hh'.le
  have hE0 : 0≤E := by
    change 0≤X*S*(ζ+2*(3*ρ+400*(1000*X^3*ζ)^2)+96/h)+ρ
    refine add_nonneg (mul_nonneg (mul_nonneg hX0 hS) ?_) hρ
    exact add_nonneg (add_nonneg hζ (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by norm_num) hρ) (mul_nonneg (by norm_num) (sq_nonneg _)))))
      (div_nonneg (by norm_num) hh'.le)
  have hE1 : E≤1 := hE.le.trans (hr.trans (by norm_num))
  have hρU : ρ≤8*X*ζ := by
    unfold ρ
    calc
      _ = (8*S)*(1/h) := by rw [one_div,div_eq_mul_inv]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hSX (by norm_num)) hInv
        (div_nonneg (by norm_num) hh'.le) (mul_nonneg (by norm_num) hX0)
  have hPaid (u : ℕ) (hu : u≤offShortReleaseCutoff L N+1) :=
    off_native_retained_numeric_dial X ζ E ρ ζ u hX hζ hE0 hE1 hE.le hρ hρU hζ le_rfl
      ((by exact_mod_cast hu : (u:ℝ)≤((offShortReleaseCutoff L N+1:ℕ):ℝ)).trans hCut.1) hStrong
  obtain ⟨hδ0,hδ1,_,_,_⟩ := hPaid 0 (Nat.zero_le _)
  have hη0 : 0≤η := by
    change 0≤10000*(Real.exp 1)^2*X^4*ζ
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hX0 _)) hζ
  have hη1 : η≤1 := by change 10000*(Real.exp 1)^2*X^4*ζ≤1; nlinarith only [hStrong]
  exact ⟨hδ0,hδ1,hη0,hη1,fun u hu=>(hPaid u hu).2.2.2.1⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
