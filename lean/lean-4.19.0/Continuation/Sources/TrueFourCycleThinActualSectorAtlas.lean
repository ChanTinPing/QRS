module

public import TrueFourCycleThinRetainedPathAtlas
public import TrueFourCycleThinFullZeroCoverage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Topology
noncomputable section

def offThinRetainedSectorSelect (N d L : ℕ) (G : Graph) (base : Offer)
    (s : OffSecondSector) (z : DegreeGateHostMarkedObject) : Prop :=
  degreeGateNativePositiveCount N d G z≤longInjectiveMiddleLogCut N 10 ∧
    offThinOriginalMarkTag N d L G base z=s

def offThinRetainedSectorHost (N d L : ℕ) (G : Graph) (base : Offer) (s : OffSecondSector) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide (offThinRetainedSectorSelect N d L G base s z)) true

def OffThinRetainedSectorPathSmall (r L : ℕ) (base : Offer)
    (depth : ℕ→ℕ→ℕ) (s : OffSecondSector) : Prop :=
  ∀ η : ℝ,0<η→Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
      (traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w ∧
        η*(N:ℝ)^(3/2:ℝ)< |offThinHostScorePath
          (fun n i G=>offThinRetainedSectorHost n (depth n i) L G base s) N w|))) atTop (𝓝 0)

theorem off_thin_native_empty_sector_score (N d L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d L G base .injectiveDisjoint=0 := by
  unfold offThinRetainedSectorHost
  rw [off_thin_original_bank_score]
  have hEmpty : (offThinOriginalBank N d G).filter
      (offThinRetainedSectorSelect N d L G base .injectiveDisjoint)=∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨h,_,hTag⟩ := mem_filter.mp hz
    obtain ⟨hE,_,hZ⟩ := (off_thin_original_bank_mem N d G z).mp h
    exact off_thin_original_mark_tag_no_impossible N d L G base z.1 z.2.2
      (mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp hE)),
        List.mem_toFinset.mp hE⟩) z hZ hTag
  simp [hEmpty,offNativeRetainedDialScore]

theorem off_thin_actual_empty_sector_path (r L : ℕ) (base : Offer) (depth : ℕ→ℕ→ℕ) :
    OffThinRetainedSectorPathSmall r L base depth .injectiveDisjoint := by
  intro η hη
  refine (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)).congr' ?_
  apply Eventually.of_forall
  intro N
  symm
  unfold prob
  apply sum_eq_zero
  intro w hw
  have hBad : ¬(traceGood (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w ∧
      η*(N:ℝ)^(3/2:ℝ)< |offThinHostScorePath
        (fun n i G=>offThinRetainedSectorHost n (depth n i) L G base .injectiveDisjoint) N w|) := by
    rintro ⟨hGuard,hLarge⟩
    have hZero : offThinHostScorePath
        (fun n i G=>offThinRetainedSectorHost n (depth n i) L G base .injectiveDisjoint) N w=0 := by
      unfold offThinHostScorePath
      apply sum_eq_zero
      intro i hi
      let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
      have hG : offLongRootJointGuard r N i G := by
        simpa only [G,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
          longInjective_accepted_stage_good (offLongRootJointGuard r N) 0
            (physicalCompleteGraph N) w hGuard i (mem_Ico.mp hi).2.le
      exact off_thin_native_empty_sector_score N (depth N i) L G base hG.1.2.2
    rw [hZero,abs_zero] at hLarge
    exact (not_le.mpr hLarge) (mul_nonneg hη.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  simp [bit,hBad]

/-- All nonempty retained sectors are priced at one pre-rank depth.
The residual outside their shared positive-count cut is paid by
the actual middle and final-depth bounds. -/
theorem off_thin_actual_path_of_native_sector_tails
    (base : Offer) (L : ℕ→ℕ) (D : ℕ→ℕ→ℕ→ℕ)
    (hPaid : ∀ r (depth : ℕ→ℕ→ℕ),(∀ N i,D r N i≤depth N i) →
      ∀ s : OffSecondSector,s≠.injectiveDisjoint→OffThinRetainedSectorPathSmall r (L r) base depth s) :
    NativeThinSignedPathSmall base := by
  apply off_thin_signed_path_of_retained_paid_partition 0 base D
    (fun r N _ d G s=>offThinRetainedSectorSelect N d (L r) G base s)
  · intro r
    exact Eventually.of_forall (fun N i hi d hd G hg z hz=>by
      unfold offThinRetainedSectorSelect
      constructor
      · intro hk
        refine ⟨offThinOriginalMarkTag N d (L r) G base z,⟨hk,rfl⟩,?_⟩
        exact fun s h=>h.2.symm
      · exact fun s h=>h.1)
  · intro r depth hD s
    by_cases h : s=.injectiveDisjoint
    · subst s
      exact off_thin_actual_empty_sector_path r (L r) base depth
    · exact hPaid r depth hD s h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
