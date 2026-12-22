module

public import TrueFourCycleThinPositiveShortPrice
public import TrueFourCycleLongInjectiveFullZeroPositiveShortBank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

def offThinPositiveShortSelect (N d L : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject) : Prop :=
  ∃ h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G,
    longInjectiveOriginalFullZeroAt N d G base z h ∧
      offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 ∧
      longInjectiveZeroCell L z=.positiveShort

private theorem off_thin_positive_short_at_root
    (N d L J : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hτ : τ∈liveProposals (physicalCompleteOffers N) G)
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e.val τ)
    (hJ : J≤2*d) :
    z∈offShortActualRootRoster N d 0 L J G base e hS ↔
      offThinPositiveShortSelect N d L G base z ∧ degreeGateNativePositiveCount N d G z≤J := by
  change z∈longInjectiveActualOrientedRootSet N d 0 L J G base e hS ↔ _
  rw [longInjective_actual_oriented_root_window_filter N d 0 L L J (2*d) G base e hS hJ le_rfl (Or.inl rfl),
    mem_filter,←longInjective_original_positive_short_bank_exact N d L G base τ e hS he hτ z hz]
  refine and_congr ?_ Iff.rfl
  unfold longInjectiveZeroCellSet offThinPositiveShortSelect
  rw [mem_filter,longInjective_original_fullZero_read N d G base e.val τ he z]
  constructor
  · rintro ⟨⟨hz',hNN,hP⟩,hShort⟩
    exact ⟨longInjective_original_root_mark_native_sector N d G e.val τ he z hz',hP,hNN,hShort⟩
  · rintro ⟨_,hP,hNN,hShort⟩
    exact ⟨⟨hz,hNN,hP⟩,hShort⟩

/-- The literal original bank at a positive-count cutoff. The
archive's short support is exactly this finite set. -/
theorem off_thin_positive_short_global_bank_eq
    (N d L J : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) (hJ : J≤2*d) :
    offShortActualAllRootRoster N d 0 L J G base=
      (offThinOriginalBank N d G).filter (fun z=>offThinPositiveShortSelect N d L G base z ∧
        degreeGateNativePositiveCount N d G z≤J) := by
  have hSort (e : CutEdge G) : e.val.1≤e.val.2 :=
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp e.property))).1.le
  have hEdge (e : CutEdge G) :
      e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp e.property)),
      List.mem_toFinset.mp e.property⟩
  unfold offShortActualAllRootRoster
  rw [dite_eq_left hSort]
  ext z
  constructor
  · intro hz
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hz
    obtain ⟨τ,hτ,hT⟩ := mem_biUnion.mp he
    obtain ⟨k,_,hK⟩ := mem_biUnion.mp hT
    obtain ⟨hRoot,hType,_⟩ := off_short_native_one_cell_keys N d k 0 L J G base τ e hSort hK
    have hO : z∈longInjectiveOriginalRootMarkBank N d G e.val τ := (mem_filter.mp (mem_filter.mp hK).1).1
    have hPart := (off_thin_positive_short_at_root N d L J G base τ e hSort (hEdge e) hτ z hO hJ).mp he
    apply mem_filter.mpr
    refine ⟨(off_thin_original_bank_mem N d G z).mpr ⟨hRoot.symm ▸ e.property,hType.symm ▸ hτ,?_⟩,hPart⟩
    simpa only [hRoot,hType] using hO
  · intro hz
    obtain ⟨hOrig,hPay⟩ := mem_filter.mp hz
    obtain ⟨hE,hT,hZ⟩ := (off_thin_original_bank_mem N d G z).mp hOrig
    let e : CutEdge G := ⟨z.1,hE⟩
    exact mem_biUnion.mpr ⟨e,mem_attach _ _,
      (off_thin_positive_short_at_root N d L J G base z.2.2 e hSort (hEdge e) hT z hZ hJ).mpr hPay⟩

#print axioms off_thin_positive_short_global_bank_eq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
