module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkWholeClockBill
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

private theorem off_long_root_eventually_long_window (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,2*L≤longInjectiveMiddleLogCut N 10 := by
  let C := (36*Real.exp 2+10)/Real.log 2
  have hC : 0<C := by unfold C; exact div_pos (by positivity) (Real.log_pos (by norm_num))
  have hL : Tendsto (fun N : ℕ=>Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually_ge_atTop ((2*(L:ℝ))/C)] with N hN
  have h : 2*(L:ℝ)≤C*Real.log (N:ℝ) := by
    calc
      _ ≤ Real.log (N:ℝ)*C := (div_le_iff₀ hC).mp hN
      _ = _ := mul_comm _ _
  have hJ := h.trans (Nat.le_ceil (C*Real.log (N:ℝ)))
  exact_mod_cast hJ

/-- True empty-common-history long root fork. The field is the literal
ordered native coefficient, the cut is the true .15→H accepted interval,
the center is fixed nominal, and the extra seam h is paid once. -/
theorem off_long_root_actual_absolute_tail :
    ∃ L₀ : ℕ, ∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,
      (∀ N i,D N i≤depth N i) → ∀ (base : Offer) (ε : ℝ),0<ε →
      Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
        (ε*(N:ℝ)^(3/2:ℝ) < abs (∑ i∈range (lowerCommonSteps N),∫ a in (0:ℝ)..1,(1-a)*
            offLongRootActualScore L base (fun n _=>longInjectiveMiddleLogCut n 10) depth N i
              (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w) a))))
        atTop (𝓝 0) := by
  obtain ⟨r,hGuard⟩ := off_long_root_joint_accepted_guard_failure
  obtain ⟨q,hCount⟩ := off_long_root_actual_count_schedule r
  obtain ⟨C,hC,hGrad⟩ := off_long_root_sharp_actual_gradient
  let b := longInjectiveGradGain
  let g := 3*b/8
  have hb : 0<b := by
    unfold b longInjectiveGradGain
    exact div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hBg : 0<b-g := by unfold g; linarith
  refine ⟨2*(q+1),?_⟩
  intro L hL
  obtain ⟨D,hD⟩ := off_long_root_actual_coefficient_schedule r L
  let J (N _ : ℕ) := longInjectiveMiddleLogCut N 10
  let D' (N i : ℕ) := max (D N i) (J N i+1)
  refine ⟨D',?_⟩
  intro depth hDepth base ε hε
  apply off_long_root_native_harmonic_accepted_tail L base J depth (offLongRootJointGuard r)
    (24*C*4) (b-g) (by positivity) hBg hGuard _ ε hε
  filter_upwards [hCount,hGrad,hD,off_long_root_actual_clock_numbers,
      off_long_root_actual_whole_clock_bill q L,off_long_root_eventually_long_window L,
      off_short_release_deep_guard_live_lower,eventually_ge_atTop (12:ℕ)] with
      N hCount hGrad hD hNum hBill hJL hLive hN
  intro i hi G hg dial hDial
  by_cases hStage : actualCut (3/20 : ℝ) N≤ i
  · let h := sharedBFLD N i
    let p := sharedBFLp N i
    let X := (N:ℝ)^offLongRootV
    let j := J N i
    let E := offLongRootGeomError N i q
    let η := 20000*((j+1:ℕ):ℝ)*X^3*longInjectiveDelta N i
    let S := degreeGateNormHorizon h
    let m := (G.toFinset.card:ℝ)
    have H : i≤sharedBFLH N := hg.2.1.1.1
    have hG : G.Sublist (physicalCompleteGraph N) := hg.1.2.2
    have hRows := sharedBFL_state_live hN (by norm_num [canonicalBFLM]) (by norm_num [canonicalBFLM]) hg.2.1.1
    have hm : 0< m := by
      change 0<(G.toFinset.card:ℝ)
      exact_mod_cast Finset.card_pos.mpr hRows.2.2.1
    have hMass : m=lowerCommonM₀ N-3*(i:ℝ) := by
      rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
      exact hRows.2.1
    have hOffer : m*h/6≤((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
      rw [hMass]
      exact hLive i G hg.1.1
    have hB (e : Edge) : |offShortReleaseActualGradient N base G e|≤C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b) :=
      hGrad r i G hg.2.2 base e
    obtain ⟨h1,hδ,_,_,_,_,_,_,_,_⟩ := hNum i H
    have hh := zero_lt_one.trans_le h1
    have hp := longInjective_density_pos hN H
    have hQ : 0≤degreeGateModelQ h 1 := by unfold degreeGateModelQ; positivity
    have hE : 0≤E := by
      have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      have hLogN := Real.log_nonneg hN1
      unfold E offLongRootGeomError longInjectiveLinkWindowError longInjectiveLinkBaseError
        longInjectiveDegreeRelative longInjectiveDegreeThreshold
      positivity
    have hη : 0≤η := by unfold η; positivity
    have hDepth1 : D N i≤depth N i := (le_max_left _ _).trans (hDepth N i)
    have hDepth2 : j+1≤depth N i := (le_max_right _ _).trans (hDepth N i)
    have hRaw := hD i G hg _ hDepth1 base dial hDial
    have hLegal (u : ℕ×ℕ) (hu : u∈offNativeRootForkLongLengths j L) :
        (L<u.1∨L<u.2) ∧ 2≤u.1+u.2 ∧ u.1<depth N i ∧ u.2<depth N i := by
      have hLong := (mem_filter.mp hu).2
      have hClip := (mem_filter.mp (mem_filter.mp hu).1).2
      exact ⟨hLong,by omega,by omega,by omega⟩
    have hRoots (xs) (hxs : xs∈offLongRootLiveDirections N G) :
      |offShortReleaseActualGradient N base G (edge xs.1 xs.2)|≤C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b) ∧
      0≤(fun _ : ℕ×ℕ=>p) xs ∧ (fun _ : ℕ×ℕ=>p) xs≤p := ⟨hB _,hp.le,le_rfl⟩
    have hPaid := off_long_root_finite_host_price N j L (depth N i) G hG base dial h
      (degreeGateModelQ h 1) (C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b)) p E η hh hQ
      (by positivity) hp.le hE hη hJL (fun _=>p) (offShortReleaseActualGradient N base G)
      hRoots (fun e _=>hB e) hLegal
      (fun xs hxs u hu=>hCount i G hg L hL u hu xs hxs) hRaw
    refine off_long_root_whole_price_normalize N i j L (depth N i) hN hi.le hStage base G hG
      dial C b g 4 hC.le (by norm_num) J depth rfl rfl hm hOffer ?_
    refine hPaid.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hBill i H
  · have hp : 0≤offLongRootNativeHarmonic (24*C*4) (b-g) N i := by
      have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      have hM := (integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
        (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hN).1
      have hM' : 0<lowerCommonM₀ N-3*(lowerCommonSteps N:ℝ) :=
        (Real.rpow_pos_of_pos hN0 _).trans_le (by simpa [lowerCommonM₀,lowerCommonSteps] using hM)
      have hi' : (i:ℝ)≤lowerCommonSteps N := by exact_mod_cast hi.le
      unfold offLongRootNativeHarmonic
      exact div_nonneg (by positivity) (by linarith)
    simpa only [offLongRootActualScore,ite_eq_right hStage,abs_zero] using hp

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
