module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkSharpGradient
public import TrueFourCycleLongInjectiveJointGuard
public import BookJointSurvivalCanonicalFailure
public import BookJointSurvivalPhysicalStripeTransfer
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offLongRootSharpGuard (N i : ℕ) (G : Graph) : Prop :=
  sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G ∧
    ¬longInjectiveDegreeBad N ⟨G,i,fun _=>0,fun _=>0⟩

/-- The sharpened stripe and realized degree event on the original
unprotected accepted trace. The tracked center/compensator are not
part of either predicate. -/
theorem off_long_root_sharp_accepted_guard_failure :
    Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (offLongRootSharpGuard N) 0 (physicalCompleteGraph N) w)))
      atTop (𝓝 0) := by
  have hγ := longInjective_exponents.2.2.1
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := ((tendsto_rpow_neg_atTop hγ).comp hNat).const_mul (bflSignedWeight canonicalBFLM 1 0)
  rw [mul_zero] at hPow
  have hδ := hPow.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))
  have hLim := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hNat).const_mul 3
  rw [mul_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall (fun n=>by
      unfold prob
      exact Finset.sum_nonneg fun w hw => mul_nonneg ((independentOffPrefixLaw n).weight_nonneg w hw)
        (by unfold bit; split <;> norm_num))
  · filter_upwards [eventually_longInjective_joint_guard_tail 1 (by norm_num),
      hδ,eventually_ge_atTop (12:ℕ)] with N hJoint hδN hN
    let H := lowerCommonSteps N
    let T := physicalCompleteOffers N
    let G := physicalCompleteGraph N
    let P := fun z : TrackingState => ¬offLongRootSharpGuard N z.index z.graph
    let Q := fun z : TrackingState => longInjectiveDegreeBad N z ∨ ¬longInjectiveStripe N z
    let R := physicalCompleteStateOK N
    let z := physicalCompleteTrackingState N
    have hLive (i : ℕ) (g : Graph) (_ : CompleteAcceptedAt N i g)
        (hg : offLongRootSharpGuard N i g) : (liveProposals T g).Nonempty := by
      have hBefore := hg.1
      have hi := hBefore.1
      have hd : longInjectiveDelta N i<1 := by
        apply lt_of_le_of_lt _ hδN
        exact mul_le_mul_of_nonneg_left ((sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma)
          hN hi (by norm_num [canonicalBFLM])).2) longInjective_weight_pos.le
      have hData := sharedBFL_state_live hN (by norm_num [canonicalBFLM])
        (by norm_num [canonicalBFLM]) hBefore
      obtain ⟨e,he⟩ := hData.2.2.1
      have hw := hData.2.2.2.2 e (List.mem_toFinset.mp he)
      have hh : 0<sharedBFLD N i := by
        unfold sharedBFLD
        exact mul_pos (by exact_mod_cast (show 0<N by omega))
          (pow_pos (longInjective_density_pos hN hi) _)
      have hpos : 0<((trackingWedges T g e).card:ℝ) := by
        have hPos := mul_pos (sub_pos.mpr hd) hh
        unfold longInjectiveDelta at hPos
        unfold T
        linarith only [(abs_le.mp hw).1,hPos]
      obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (trackingWedges T g e).card by exact_mod_cast hpos)
      obtain ⟨hT,hA,_⟩ := mem_filter.mp hq
      exact ⟨q,mem_filter.mpr ⟨hT,hA⟩⟩
    have hTrace := prefix_bad_trace_eq_tracking_no_exhaustion T
      (CompleteAcceptedAt N) (offLongRootSharpGuard N)
      (fun i g t hR ht=>CompleteAcceptedAt.step hR (mem_filter.mp ht).2)
      hLive H z CompleteAcceptedAt.start
    have hPQ : trackingHit T ∅ (fun _=>False) P H z =
        trackingHit T ∅ (fun _=>False) Q H z := by
      apply trackingHit_congr_on_reached_prefix T ∅ (fun _=>False) P Q R H H z
        (physicalCompleteStateOK_start N) (by simp [z,physicalCompleteTrackingState])
      · intro w t hw ht
        exact physicalCompleteStateOK_next hw (mem_filter.mp ht).2.1
      · intro w hw hi
        unfold P Q offLongRootSharpGuard
        rw [sharedBFLBeforeStrips_iff]
        change (¬((w.index≤sharedBFLH N ∧ physicalCompleteStateOK N w ∧ longInjectiveStripe N w) ∧
          ¬longInjectiveDegreeBad N w)) ↔ _
        have hi' : w.index≤sharedBFLH N := hi
        change physicalCompleteStateOK N w at hw
        tauto
    have hCut : trackingHit T ∅ (fun _=>False) Q H z =
        trackingHit T ∅ (fun u=>H≤u.index) Q H z := by
      let Q' := fun u : TrackingState=>u.index≤H ∧ Q u
      have hSame (stop : TrackingState→Prop) :
          trackingHit T ∅ stop Q H z=trackingHit T ∅ stop Q' H z := by
        apply trackingHit_congr_on_reached_prefix T ∅ stop Q Q' R H H z
          (physicalCompleteStateOK_start N) (by simp [z,physicalCompleteTrackingState])
        · intro w t hw ht
          exact physicalCompleteStateOK_next hw (mem_filter.mp ht).2.1
        · intro w _ hi
          exact ⟨fun h=>⟨hi,h⟩,And.right⟩
      rw [hSame (fun _=>False),hSame (fun u=>H≤u.index)]
      simpa only [false_or] using trackingHit_accepted_cutoff T ∅ (fun _=>False) Q' H
        (fun _ h=>h.1) H H z le_rfl (by simp [z,physicalCompleteTrackingState])
    change prob (prefixLaw T H G) _≤_
    have hTrace' : prob (prefixLaw T H G) (fun w=>decide (¬traceGood (offLongRootSharpGuard N) 0 G w)) =
        trackingHit T ∅ (fun _=>False) P H z := by
      simpa only [P,G,z,physicalCompleteTrackingState,decide_not] using hTrace
    rw [hTrace',hPQ,hCut]
    exact hJoint

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
