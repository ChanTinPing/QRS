module

public import TrueFourCycleLongInjectiveFullZeroEmptyCells
public import TrueFourCycleLongInjectiveActualOrdinaryMembership
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The positively shared bank without either cut. k counts births
strictly before the final shared birth, not every common birth. -/
def longInjectiveNativePositiveRaw
    (N d : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) (z : DegreeGateHostMarkedObject) : Prop :=
  ∃ k, offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G)
    e.val d k τ z.2.1.1 z.2.1.2 ∧
    offShortTrueNonnested τ z.2.1.1 z.2.1.2 ∧
    (offShortActualFootprintTable N d k G base τ e hS z.2.1.1 z.2.1.2).fullZero

theorem longInjective_original_fullZero_positive_iff
    (N d : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e.val τ) :
    z∈longInjectiveOriginalFullZeroBank N d G base e.val τ he ∧ 0<longInjectiveCommonCount z ↔
      longInjectiveNativePositiveRaw N d G base τ e hS z := by
  classical
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  let W := x.1.val.1
  let V := x.2.1.val.1
  let z : DegreeGateHostMarkedObject := (e.val,(W,V),τ)
  let T := liveProposals (physicalCompleteOffers N) G
  let U := (degreeGatePhysicalTauRoster N d G e.val τ).toList
  have hs : x∈degreeGateTwoMarks U := hx
  have HH := degree_gate_two_marks_roster U (Finset.nodup_toList _) x.1 x.2.1 x.2.2 hs
  have hτ := (mem_filter.mp (Finset.mem_toList.mp HH.1)).2
  have hτ' := (mem_filter.mp (Finset.mem_toList.mp HH.2.1)).2
  have hLeft : DegreeGateWordOfferOK T e.val d W τ := by
    apply (degree_gate_direct_roster_spec T d e.val none W τ).mp
    rw [show (W,τ)=x.1.val from Prod.ext rfl hτ.symm]
    exact x.1.property
  have hRight : DegreeGateWordOfferOK T e.val d V τ := by
    apply (degree_gate_direct_roster_spec T d e.val none V τ).mp
    rw [show (V,τ)=x.2.1.val from Prod.ext rfl hτ'.symm]
    exact x.2.1.property
  have hZ := longInjective_original_root_mark_native_sector N d G e.val τ he z hz
  let k := longInjectiveCommonCount z-1
  have hPos (hK : 0<longInjectiveCommonCount z) : longInjectiveCommonCount z=k+1 := by unfold k; omega
  have hEq (j : ℕ) (hJ : longInjectiveCommonCount z=j+1) :
      (offShortActualFootprintTable N d j G base τ e hS W V).fullZero ↔
        longInjectiveOriginalFullZeroAt N d G base z hZ := by
    have hS' : z∈degreeGateNativeMarkedSector N d W.length V.length (j+1) G := by
      simpa only [hJ] using hZ
    have H := off_short_actual_footprint_table_full N d j G base τ e hS W V hS'
    unfold OffShortNativeFootprintData.fullZero
    rw [H.1,H.2,longInjective_full_zero_card_iff]
    exact (longInjective_original_fullZero_reindex N d (j+1) G base z hJ hZ hS').symm
  constructor
  · rintro ⟨hFull,hK⟩
    obtain ⟨_,hNN,hInj⟩ := (longInjective_original_fullZero_read N d G base e.val τ he z).mp hFull
    have hShared (i : ℕ) : DegreeGateSharedIndex W V i↔i<k+1 := by
      rw [←hPos hK]
      exact (longInjective_common_count_spec W V).2.2 i
    exact ⟨k,⟨hLeft,hRight,hShared⟩,hNN,(hEq k (hPos hK)).mpr hInj⟩
  · rintro ⟨j,hA,hNN,hTable⟩
    have hJ : longInjectiveCommonCount z=j+1 := longInjective_common_count_unique W V hA.2.2
    exact ⟨(longInjective_original_fullZero_read N d G base e.val τ he z).mpr
      ⟨hz,hNN,(hEq j hJ).mp hTable⟩,lt_of_lt_of_eq (Nat.succ_pos j) hJ.symm⟩

theorem longInjective_original_positive_long_exact
    (N d L : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hτ : τ∈liveProposals (physicalCompleteOffers N) G)
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e.val τ) :
    z∈longInjectiveZeroCellSet L
      (longInjectiveOriginalFullZeroBank N d G base e.val τ
        (mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩)) .positiveLong ↔
    z∈longInjectiveActualSelectedRootRoster N d 0 L (2*d) G base := by
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
  rw [longInjective_native_ordinary_membership N d L G base τ e hS hComp hτ z hz]
  simp only [longInjectiveZeroCellSet,mem_filter,longInjective_zero_positive_long_iff]
  rw [←and_assoc,longInjective_original_fullZero_positive_iff N d G base τ e hS he z hz]
  constructor
  · rintro ⟨⟨k,hA,hnn,hFull⟩,hRect⟩
    exact ⟨k,hA,hnn.1,hnn.2,hFull,(longInjective_raw_rect_native_positive L k z hA.2.2).mp hRect⟩
  · rintro ⟨k,hA,hL,hR,hFull,hOut⟩
    exact ⟨⟨k,hA,⟨hL,hR⟩,hFull⟩,(longInjective_raw_rect_native_positive L k z hA.2.2).mpr hOut⟩

/-- The exact positive short rectangle predicate on the same raw
bank. The fixed time-window cutoff, if later used for proving a
price, is not part of this endpoint partition. -/
theorem longInjective_original_positive_short_exact
    (N d L : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e.val τ) :
    z∈longInjectiveZeroCellSet L (longInjectiveOriginalFullZeroBank N d G base e.val τ he) .positiveShort ↔
    ∃ k, offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G)
      e.val d k τ z.2.1.1 z.2.1.2 ∧
      offShortTrueNonnested τ z.2.1.1 z.2.1.2 ∧
      (offShortActualFootprintTable N d k G base τ e hS z.2.1.1 z.2.1.2).fullZero ∧
      z.2.1.1.length≤k+1+L ∧ z.2.1.2.length≤k+1+L := by
  simp only [longInjectiveZeroCellSet,mem_filter,longInjective_zero_positive_short_iff]
  rw [←and_assoc,longInjective_original_fullZero_positive_iff N d G base τ e hS he z hz]
  constructor
  · rintro ⟨⟨k,hA,hNN,hZero⟩,hRect⟩
    have H := longInjective_common_count_unique z.2.1.1 z.2.1.2 hA.2.2
    unfold longInjectiveRawRect longInjectiveCommonCount at hRect
    rw [H] at hRect
    exact ⟨k,hA,hNN,hZero,by omega,by omega⟩
  · rintro ⟨k,hA,hNN,hZero,hL,hR⟩
    refine ⟨⟨k,hA,hNN,hZero⟩,?_⟩
    unfold longInjectiveRawRect longInjectiveCommonCount
    rw [longInjective_common_count_unique z.2.1.1 z.2.1.2 hA.2.2]
    exact ⟨by omega,by omega⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
