module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRootStopped
public import TrueFourCycleIndependentOffShortActualReleaseFixedSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

private def offShortFreshReferenceWidth (L B N i : ℕ) : ℝ :=
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let W := offShortReleasePortWidth N L h
  offShortActualEndpointBudget N i ((N:ℝ)^offShortReleaseV*W)
    (degreeGateModelQ h 1*W) (offShortReleaseRelativeEta N i)
    (offShortReleaseMAt B L N i) (offShortReleaseCutoff L N+1)

set_option maxHeartbeats 900000 in
/-- Pay the fresh scalar with the same accepted-grid harmonic
envelope already used by the injective cells. The omitted-name
term joins first-old; the exponential index shift costs exactly 2. -/
theorem off_short_fresh_actual_harmonic (L B a b : ℕ) (ha : a≤L) (hb : b≤L) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),
      (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
        offShortFreshStoppedWidth L B a b N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  have hv := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  obtain ⟨C,hC,hRelax⟩ := off_short_release_relaxation_scalar B L
  have hU := (off_short_release_endpoint_fixed_hSum B L).const_mul (4:ℝ)
  simp only [mul_zero] at hU
  suffices hBoth : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range (lowerCommonSteps N),
      let g := 2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i
      0 ≤ g*offShortFreshStoppedWidth L B a b N i ∧ g*offShortFreshStoppedWidth L B a b N i ≤
        4*(g*offShortFreshReferenceWidth L B N i) by
    apply squeeze_zero' _ _ hU
    · filter_upwards [hBoth] with N hharm
      exact div_nonneg (Finset.sum_nonneg fun i hi=>(hharm i hi).1) (by positivity)
    · filter_upwards [hBoth] with N hharm
      rw [←mul_div_assoc,Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi=>(hharm i hi).2) (by positivity)
  ·
    filter_upwards [off_fresh_short_deep_gradient_parameters hv hv5,
      off_short_release_actual_eta L,off_short_release_actual_harmonic_grid,
      hRelax,eventually_ge_atTop (12:ℕ),
      ((tendsto_rpow_atTop (show 0<2*offDeepEta by norm_num [offDeepEta])).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).eventually_ge_atTop
        (Real.exp 2)] with N hNum hEta hMass hRel hN hBig
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hharm (i : ℕ) (hi : i∈range (lowerCommonSteps N)) :
        0≤(2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
          offShortFreshStoppedWidth L B a b N i ∧
        (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
          offShortFreshStoppedWidth L B a b N i≤
        4*((2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
          offShortFreshReferenceWidth L B N i) := by
      have hi0 := (Finset.mem_range.mp hi).le
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let S := degreeGateNormHorizon h
      let ζ := offShortReleaseStripe N i
      let η := offShortReleaseRelativeEta N i
      let q := degreeGateModelQ h 1
      let J := offShortReleaseCutoff L N
      let M : ℝ := offShortReleaseOldCap L N
      let W₀ := 6*((N:ℝ)*h)*((a+b).choose a:ℝ)*S^(1+a+b)
      let W := offShortReleasePortWidth N L h
      let D := offShortReleaseRelaxationPrice B L N h ζ
      let E := (2:ℝ)⁻¹^(J+1)*(9*Real.exp 4)*h^2
      have hi' : i≤actualCut offDeepEta N := by
        have hiCut := hi0
        norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hiCut ⊢
        exact hiCut
      have hEq : sharedBFLD N i=h := by
        change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
        rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
        rfl
      obtain ⟨hX,_,hh,hInv,hζ1,_,_⟩ := hNum i hi'
      rw [hEq] at hh hInv
      have hp : 0<h := by linarith
      have hq : 0≤q := by unfold q degreeGateModelQ; positivity
      have hζ : 0≤ζ := (div_nonneg (by norm_num) hp.le).trans hInv
      have hη : 0≤η := (hEta i hi0).2.2.1
      have hζη : ζ≤η := by
        have hx : 1≤((N:ℝ)^offShortReleaseV)^4 := one_le_pow₀ hX
        have he : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
        unfold η offShortReleaseRelativeEta
        apply le_mul_of_one_le_left hζ
        have he2 : 1≤(Real.exp 1)^2 := one_le_pow₀ he
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) he2) hx
      obtain ⟨_,_,hLo,hUp⟩ := wheel_integerCut_corridor hN
        (show 0≤offDeepEta by norm_num [offDeepEta])
        (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi'
      have hS : 1≤S := by
        have hLog := Real.log_le_log (Real.exp_pos 2) (show Real.exp 2≤1+2*h by
          have hh' : Real.exp 2 ≤ h := hBig.trans hLo
          linarith only [hh',hh])
        rw [Real.log_exp] at hLog
        unfold S degreeGateNormHorizon
        linarith
      obtain ⟨hD,_,hEffective⟩ := hRel h ζ hh hUp hζ hζ1
      have hW₀ : 0≤W₀ := by unfold W₀; positivity
      have hW : W₀≤W := by
        have hLocal : (6:ℝ)≤offShortReleaseLocalWidth a b := by
          let u := a+1+b
          have hu : (1:ℝ)≤u := by exact_mod_cast (show 1≤u by dsimp [u]; omega)
          have hu2 : (2:ℝ)≤2^(u+1) := by
            simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (show 1≤u+1 by omega)
          have hu1 : (1:ℝ)≤2^u := one_le_pow₀ (by norm_num)
          change 6≤3*2^(u+1)*(((u:ℝ)+2)^2+((a+2)*(b+2)*u:ℕ)*((u:ℝ)+2)^3)*2^u
          have hUnit : (1:ℝ) ≤ ((u:ℝ)+2)^2 + ((a+2)*(b+2)*u:ℕ)*((u:ℝ)+2)^3 :=
            le_add_of_le_of_nonneg (one_le_pow₀ (by linarith only [hu])) (by positivity)
          calc
            (6 : ℝ) = 3*2*1*1 := by norm_num
            _ ≤ _ := by gcongr
        unfold W offShortReleasePortWidth
        refine le_trans ?_ (Finset.single_le_sum (f:=fun m=>∑ j∈(range (L+1)).filter
          (fun j=>j ≤ m ∧ m-j≤L), (m.choose j:ℝ)*S^(m+1)*
            (offShortReleaseLocalWidth j (m-j)*((N:ℝ)*h)))
          (fun _ _=>Finset.sum_nonneg fun _ _=>by unfold offShortReleaseLocalWidth; positivity)
          (show a+b∈range (2*L+1) from mem_range.mpr (by omega)))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _=>by unfold offShortReleaseLocalWidth; positivity)
          (show a∈(range (L+1)).filter (fun j=>j≤a+b ∧ a+b-j≤L) from
            mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩))
        rw [show a+b-a=b by omega,show a+b+1=1+a+b by omega]
        unfold W₀
        calc
          _ = ((a+b).choose a:ℝ)*S^(1+a+b)*(6*((N:ℝ)*h)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLocal (by positivity)) (by positivity)
      have hOld : (3*Real.exp 2)*M≤D := by
        have he : Real.exp 1≤4 := by
          have he := Real.exp_one_lt_d9
          linarith
        have he2 : Real.exp 2=Real.exp 1*Real.exp 1 := by
          rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
        have h3 : 3*Real.exp 2≤12*Real.exp 1 := by rw [he2]; nlinarith [Real.exp_pos 1]
        have hM : 0≤M := by unfold M; positivity
        calc
          _ ≤ (12*Real.exp 1)*M := mul_le_mul_of_nonneg_right h3 hM
          _ ≤ (12*Real.exp 1)*M*S := le_mul_of_one_le_right (by positivity) hS
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      have hFac : (1:ℝ)≤((a+b).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (a+b)
      have hX' : (0:ℝ)≤(N:ℝ)^offShortReleaseV := by positivity
      have hExp : (2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2=2*E := by unfold E; rw [pow_succ]; ring
      have hCoeff : (N:ℝ)^offShortReleaseV/((a+b).factorial:ℝ)+
          (3*Real.exp 2)*(2*h*η+ζ*h+M)+D+2*E≤
          4*((N:ℝ)^offShortReleaseV+(3*Real.exp 2)*h*η+D+E) := by
        have hZM : (3*Real.exp 2)*(ζ*h)≤(3*Real.exp 2)*(h*η) := by
          rw [mul_comm h η]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hζη hp.le) (by positivity)
        have hF := div_le_self hX' hFac
        have hE : 0≤E := by unfold E; positivity
        have hC : 0≤(3*Real.exp 2)*h*η := by positivity
        change 0 ≤ D at hD
        linarith only [hOld,hZM,hF,hE,hC,hD,hX']
      have hFactor : offShortFreshStoppedWidth L B a b N i =
          q*W₀*((N:ℝ)^offShortReleaseV/((a+b).factorial:ℝ)+
            (3*Real.exp 2)*(2*h*η+ζ*h+M)+D+2*E) := by
        unfold offShortFreshStoppedWidth W₀
        dsimp only
        rw [hExp]
        ring
      change 0 ≤ D at hD
      have hLNon : 0≤(N:ℝ)^offShortReleaseV/((a+b).factorial:ℝ)+
          (3*Real.exp 2)*(2*h*η+ζ*h+M)+D+2*E := by
        refine add_nonneg (add_nonneg (add_nonneg (div_nonneg hX' (Nat.cast_nonneg _)) ?_) hD) ?_
        · exact mul_nonneg (by positivity) (add_nonneg
            (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.le) hη)
              (mul_nonneg hζ hp.le)) (Nat.cast_nonneg _))
        · unfold E
          positivity
      have hWidth : 0≤offShortFreshStoppedWidth L B a b N i := by
        rw [hFactor]
        exact mul_nonneg (mul_nonneg hq hW₀) hLNon
      have hBudget : offShortFreshStoppedWidth L B a b N i≤4*offShortFreshReferenceWidth L B N i := by
        rw [hFactor]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hW hq) hCoeff hLNon
          (mul_nonneg hq (hW₀.trans hW))).trans_eq ?_
        unfold offShortFreshReferenceWidth offShortActualEndpointBudget
        change _=4*(q*((N:ℝ)^offShortReleaseV*W)+q*W*
          ((3*Real.exp 2)*h*η+(12*Real.exp 1)*offShortReleaseEffectiveM B L N h ζ*degreeGateNormHorizon h+(9*Real.exp 4)*(2:ℝ)⁻¹^(J+1)*h^2))
        rw [hEffective]
        unfold D E
        ring
      have hK : 0≤2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i := by
        unfold offShortReleaseGradientBound offShortReleaseLiveFloor bflSignedWeight
        rw [hEq]
        have him : 0<lowerCommonM₀ N-3*(i:ℝ) := by
          have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi0
          linarith only [hiR,hMass.1]
        change 0≤_/( (lowerCommonM₀ N-3*(i:ℝ))*h/6)
        positivity
      exact ⟨mul_nonneg hK hWidth,
        (mul_le_mul_of_nonneg_left hBudget hK).trans_eq (by ring)⟩
    exact hharm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
