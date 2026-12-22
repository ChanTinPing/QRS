module

public import TrueFourCycleThinCommonDepthNativeSplit
public import TrueFourCycleThinGuardedComponentTail
public import TrueFourCycleThinOriginalBankScore
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- The finite atlas charges each original atom once, keeping the
signed coefficient, clock weight, gradient and live denominator. -/
theorem off_thin_original_bank_score_partition
    {I : Type*} [Fintype I] (N d : ℕ) (G : Graph) (base : Offer)
    (keep : DegreeGateHostMarkedObject→Prop)
    (P : I→DegreeGateHostMarkedObject→Prop)
    (hPart : ∀ z∈offThinOriginalBank N d G,
      (keep z → ∃! j,P j z) ∧ (∀ j,P j z→keep z)) :
    offThinNativeSignedSector N d G base (fun z=>decide (keep z)) true=
      ∑ j : I,offThinNativeSignedSector N d G base (fun z=>decide (P j z)) true := by
  simp_rw [off_thin_original_bank_score]
  let A := offThinOriginalBank N d G
  let K := offShortReleaseActualGradient N base G
  let F (j : I) := offNativeRetainedDialScore N d G (A.filter (P j)) K
  have hCont (j : I) : Continuous (F j) := by
    unfold F offNativeRetainedDialScore
    simp only [mul_div_assoc]
    exact continuous_const.mul (off_native_retained_signed_dial_continuous N d G (A.filter (P j)) K 1)
  change (∫ b in (0:ℝ)..1,(1-b)*offNativeRetainedDialScore N d G (A.filter keep) K b) =
    ∑ j : I,∫ b in (0:ℝ)..1,(1-b)*F j b
  rw [←intervalIntegral.integral_finsetSum (f:=fun j : I=>fun b : ℝ=>(1-b)*F j b)
    (fun j _=>(((continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))).sub continuous_id).mul
      (hCont j)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro b _
  let f (z : DegreeGateHostMarkedObject) := K z.1*degreeGateNativeMarkedCoefficient N d G 1 b z
  have hSum :
      (∑ z∈A.filter keep,f z)=∑ j : I,∑ z∈A.filter (P j),f z := by
    simp only [sum_filter]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro z hz
    obtain ⟨hExists,hKeep⟩ := hPart z hz
    by_cases hk : keep z
    · obtain ⟨j,hj,hUniq⟩ := hExists hk
      rw [ite_eq_left hk,sum_eq_single j]
      · rw [ite_eq_left hj]
      · intro j' _ hj'
        rw [ite_eq_right (fun hj''=>hj' (hUniq j' hj''))]
      · intro h
        exact (h (mem_univ j)).elim
    · simp only [ite_eq_right hk]
      symm
      exact sum_eq_zero (fun j _=>ite_eq_right (fun hj=>hk (hKeep j hj)))
  dsimp only
  unfold F offNativeRetainedDialScore
  rw [←mul_sum]
  simp only [←sum_div,←mul_sum]
  change (1-b)*(2*(∑ z∈A.filter keep,f z)/_)=
    (1-b)*(2*(∑ j : I,∑ z∈A.filter (P j),f z)/_)
  rw [hSum]

theorem off_thin_original_retained_path_partition
    {I : Type*} [Fintype I] (N r : ℕ) (d : ℕ→ℕ) (base : Offer)
    (P : ℕ→Graph→I→DegreeGateHostMarkedObject→Prop)
    (hPart : ∀ i∈ordinaryThinBand N,∀ G,offLongRootJointGuard r N i G→
      ∀ z∈offThinOriginalBank N (d i) G,
        (degreeGateNativePositiveCount N (d i) G z≤longInjectiveMiddleLogCut N 10 →
          ∃! j,P i G j z) ∧ (∀ j,P i G j z→
          degreeGateNativePositiveCount N (d i) G z≤longInjectiveMiddleLogCut N 10))
    (w : PrefixTrace (lowerCommonSteps N))
    (hw : traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w) :
    offThinNativeRetainedPath N d base w=
      ∑ j : I,∑ i∈ordinaryThinBand N,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
        offThinNativeSignedSector N (d i) G base (fun z=>decide (P i G j z)) true := by
  unfold offThinNativeRetainedPath
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
  have hG : offLongRootJointGuard r N i G := by
    have H := longInjective_accepted_stage_good (offLongRootJointGuard r N) 0
      (physicalCompleteGraph N) w hw i (mem_Ico.mp hi).2.le
    simpa only [Nat.zero_add,G,off_thin_native_middle_prefix_host_eq] using H
  rw [←off_thin_native_retained_host_eq_signed_bank N (d i) _ G base hG.1.2.2]
  refine Eq.trans ?_ (off_thin_original_bank_score_partition N (d i) G base
    (fun z=>degreeGateNativePositiveCount N (d i) G z≤longInjectiveMiddleLogCut N 10)
    (P i G) (hPart i hi G hG))
  apply congrArg (fun tag : DegreeGateHostMarkedObject→Bool=>
    offThinNativeSignedSector N (d i) G base tag true)
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

theorem off_thin_signed_path_of_retained_paid_partition
    {I : Type*} [Fintype I] (L : ℕ) (base : Offer)
    (D : ℕ→ℕ→ℕ→ℕ)
    (P : ℕ→ℕ→ℕ→ℕ→Graph→I→DegreeGateHostMarkedObject→Prop)
    (hPart : ∀ r : ℕ,∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D r N i,∀ G,
      offLongRootJointGuard r N i G→∀ z∈offThinOriginalBank N d G,
        (degreeGateNativePositiveCount N d G z≤longInjectiveMiddleLogCut N 10 →
          ∃! j,P r N i d G j z) ∧ (∀ j,P r N i d G j z→
          degreeGateNativePositiveCount N d G z≤longInjectiveMiddleLogCut N 10))
    (hBills : ∀ (r : ℕ) (depth : ℕ→ℕ→ℕ),(∀ N i,D r N i≤depth N i)→
      ∀ (j : I) (η : ℝ),0<η→Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
        (traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w ∧
          η*(N:ℝ)^(3/2:ℝ)< |offThinHostScorePath (fun n i G=>
            offThinNativeSignedSector n (depth n i) G base
              (fun z=>decide (P r n i (depth n i) G j z)) true) N w|))) atTop (𝓝 0)) :
    NativeThinSignedPathSmall base := by
  have hDepth := fun r=>off_thin_common_depth_native_approximation r L base (D r)
  let depth (r : ℕ) := (hDepth r).choose_spec.choose
  have hD (r N i : ℕ) : D r N i≤depth r N i := (hDepth r).choose_spec.choose_spec.1 N i
  apply native_thin_signed_path_small_of_component_tails (I:=I) base
    (fun r N w j=>offThinHostScorePath (fun n i G=>
      offThinNativeSignedSector n (depth r n i) G base
        (fun z=>decide (P r n i (depth r n i) G j z)) true) N w)
  · intro r η hη
    have hApprox := (hDepth r).choose_spec.choose_spec.2.2 η hη
    filter_upwards [hApprox,hPart r] with N hApprox hPart
    intro w hw
    have hEq := off_thin_original_retained_path_partition N r (depth r N) base
      (fun i G=>P r N i (depth r N i) G)
      (fun i hi G hg=>hPart i hi (depth r N i) (hD r N i) G hg) w hw
    have hA : |ordinaryNativeThinSignedPrefixSum N base w -
        offThinNativeRetainedPath N (depth r N) base w| ≤ η*(N:ℝ)^(3/2:ℝ) := hApprox w hw
    rw [hEq] at hA
    exact hA
  · intro r j η hη
    exact hBills r (depth r) (hD r) j η hη

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
