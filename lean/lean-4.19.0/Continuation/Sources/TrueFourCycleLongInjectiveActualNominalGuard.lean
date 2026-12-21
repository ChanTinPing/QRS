module

public import TrueFourCycleLongInjectiveAcceptedRetainedTail
public import TrueFourCycleIndependentOffShortActualReleaseGradient
public import TrueFourCycleSameMOrdinaryThickGuard
public import BookJointSurvivalCanonicalFailure
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.RankPermutation
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology
noncomputable section

theorem longInjective_trace_good_add_sublist
    (P : ℕ→Graph→Prop) (g₀ : Graph) (k i : ℕ) (G : Graph) (w : PrefixTrace k)
    (hs : G.Sublist g₀) (h : traceGood P i G w) :
    traceGood (fun i F=>F.Sublist g₀ ∧ P i F) i G w := by
  induction k generalizing i G with
  | zero => exact ⟨hs,h⟩
  | succ k ih =>
    refine ⟨⟨hs,h.1⟩,h.2.1,ih (i+1) (advance G w.1) w.2 ?_ h.2.2⟩
    apply List.Sublist.trans _ hs
    cases w.1 with
    | none => exact List.Sublist.refl _
    | some t =>
      simp only [JSP960.BookSingleSurvival.PrefixMixture.advance, removeOffer]
      letI : BEq Edge := instBEqEdge_removalProcess
      exact (List.erase_sublist (α:=Edge)).trans
        ((List.erase_sublist (α:=Edge)).trans (List.erase_sublist (α:=Edge)))

/-- The nominal corrected gradient is already an actual pointwise
bound on the strong original host gate. Its fixed constant is not
absorbed at the same exponent. -/
theorem longInjective_actual_nominal_gradient_from_strong :
    ∃ C>0,∀ᶠ N : ℕ in atTop,∀ r i G,degreeGateStrongPrefix N r nativeGradientA i G→
      ∀ base e,|offShortReleaseActualGradient N base G e|≤C*(N:ℝ)^(1/2-longInjectiveGradGain) := by
  obtain ⟨C,hC,hPow⟩ := native_gradient_guard_power
  refine ⟨C,hC,?_⟩
  filter_upwards [hPow,eventually_ge_atTop (12:ℕ)] with N hN hn
  intro r i G hg base e
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hCen : |nativeDegreeScale N/(N:ℝ)-nativeDegreeScale N/(N:ℝ)|≤
      4*nativePrefixCenterRadius N*(nativeDegreeScale N/(N:ℝ)) := by
    rw [sub_self,abs_zero]
    unfold nativePrefixCenterRadius nativeDegreeScale
    positivity
  have hEq : Real.sqrt (N:ℝ)*nativePrefixCenterRadius N=(N:ℝ)^(1/2-longInjectiveGradGain) := by
    unfold nativePrefixCenterRadius longInjectiveGradGain
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hn0]
    congr 1
  unfold offShortReleaseActualGradient
  split
  · rename_i hl
    split
    · rename_i hr
      have H := hN r i G hg _ hCen base ⟨e.1,hl⟩ ⟨e.2,hr⟩
      exact H.trans_eq (by rw [mul_assoc,hEq])
    · simpa only [abs_zero] using (by positivity : 0≤C*(N:ℝ)^(1/2-longInjectiveGradGain))
  · simpa only [abs_zero] using (by positivity : 0≤C*(N:ℝ)^(1/2-longInjectiveGradGain))

/-- No union over times or conditioning on a terminal answer. The
whole original prefix guard pays the strong and sharpened events once. -/
theorem longInjective_native_nominal_trace_guard (base : Offer) :
    ∃ C>0,Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood
        (longInjectiveRetainedGradientGuard nativeGradientA C
          (fun N _=>offShortReleaseActualGradient N base) N)
        0 (physicalCompleteGraph N) w))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hGrad⟩ := longInjective_actual_nominal_gradient_from_strong
  have ha : 0<nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have haG : nativeGradientA<canonicalBFLGamma := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  let c := nativeGradientA/12
  have hc : 0<c := by unfold c; positivity
  have hca : 6*c≤nativeGradientA := by unfold c; linarith
  have hcw : 6*c≤2*sharedCutEta := by
    norm_num [c,nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hcm : 6*c≤1/2 := by norm_num [c,nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  obtain ⟨r,hStrong⟩ := degree_gate_strong_prefix_base_loss hc hca hcw hcm 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  have hLim := ((tendsto_rpow_neg_atTop (by norm_num : 0<(1:ℝ))).comp
    tendsto_natCast_atTop_atTop).const_mul 10
  rw [mul_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Filter.Eventually.of_forall (fun N=>by
      unfold prob
      apply Finset.sum_nonneg
      intro w hw
      apply mul_nonneg ((independentOffPrefixLaw N).weight_nonneg w hw)
      unfold bit
      split <;> norm_num)
  · filter_upwards [hStrong,t4_eventually_cut_gate ha haG 1 (by norm_num),
      eventually_ordinary_actual_add_sharp_guard 1 (by norm_num),hGrad] with N hStr hBase hSharp hGrad
    let T := physicalCompleteOffers N
    let G := physicalCompleteGraph N
    let H := lowerCommonSteps N
    let P := actualRankLaw T
    let F := longInjectiveRetainedGradientGuard nativeGradientA C
      (fun N _=>offShortReleaseActualGradient N base) N
    let U := actualRankGate T H G (t4ActualGood N nativeGradientA)
    let V := actualRankGate T H G (degreeGateStrongPrefix N r nativeGradientA)
    let W := actualRankGate T H G (ordinaryThickGood N r nativeGradientA)
    let bad := fun w : PrefixTrace H=>decide (¬traceGood F 0 G w)
    have hS : prob P (fun x=>U x && !V x)≤2*(N:ℝ)^(-1:ℝ) := hStr
    have hB : prob P (fun x=> !U x)≤5*(N:ℝ)^(-1:ℝ) := hBase
    have hW : prob P (fun x=>V x && !W x)≤3*(N:ℝ)^(-1:ℝ) :=
      hSharp H le_rfl r nativeGradientA
    have hMono : ∀ i G',G'.Sublist G ∧ ordinaryThickGood N r nativeGradientA i G'→F i G' := by
      intro i G' h
      let z : TrackingState := ⟨G',i,fun _=>0,fun _=>0⟩
      have hOld : t4ActualGood N nativeGradientA i G' := h.2.1.1
      have hi : i≤sharedBFLH N := hOld.1.1.1
      have hz : physicalCompleteStateOK N z := hOld.1.1.2.1
      have hs : longInjectiveStripe N z := not_not.mp (fun hs=>h.2.2 (Or.inr hs))
      have hd : ¬longInjectiveDegreeBad N z := fun hd=>h.2.2 (Or.inl hd)
      exact ⟨⟨h.1,hOld,(sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mpr
        ⟨hi,hz,hs⟩,hd⟩,fun e _=>hGrad r i G' h.2.1 base e⟩
    have hPass (w : PrefixTrace H) (hw : traceGood (ordinaryThickGood N r nativeGradientA) 0 G w) :
        traceGood F 0 G w :=
      traceGood_pointwise_mono hMono H 0 G w
        (longInjective_trace_good_add_sublist _ G H 0 G w (List.Sublist.refl _) hw)
    change prob (prefixLaw T H G) bad≤_
    rw [←rank_accepted_prefix_probability T H G (completeInitial_nodup N) bad]
    have hBad : prob P (fun x=>bad (acceptedTrace H (scan G (rankList x)).2))≤prob P (fun x=> !W x) := by
      apply prob_mono_on P _ _
      intro x _ hx
      by_cases hw : W x=true
      · exact False.elim ((of_decide_eq_true hx) (hPass _ (of_decide_eq_true hw)))
      · cases hWx : W x
        · rfl
        · exact (hw hWx).elim
    refine hBad.trans ?_
    have hSplit := prob_mono_on P (fun x=> !W x)
      (fun x=> ((!U x) || (U x && !V x)) || (V x && !W x)) (by
        intro x _ hx; cases hU : U x <;> cases hV : V x <;> simp_all)
    exact hSplit.trans ((finite_prob_or_bound P _ _).trans
      ((add_le_add_right (finite_prob_or_bound P _ _) _).trans
        (by dsimp only [Function.comp_apply]; linarith only [hS,hB,hW])))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
