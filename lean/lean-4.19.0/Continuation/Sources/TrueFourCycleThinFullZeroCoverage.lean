module

public import TrueFourCycleThinOriginalSectorReadout
public import TrueFourCycleThinEmptyLongWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private theorem off_thin_injective_or_iff (n s e t : Bool) (loss m cut : ℕ) :
    (offSecondSector n s e t loss m cut=.injectiveShort ∨
      offSecondSector n s e t loss m cut=.injectiveLong ∨
      offSecondSector n s e t loss m cut=.injectiveDisjoint) ↔ n=false ∧ loss=0 := by
  cases n <;> cases s <;> cases e <;> cases t <;>
    by_cases h₀ : loss=0 <;> by_cases h₁ : loss=1 <;> by_cases h₂ : loss=2 <;>
      by_cases hm : m<cut <;> simp [offSecondSector,h₀,h₁,h₂,hm]

theorem off_thin_original_full_zero_tag_iff
    (N d L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    (offThinOriginalMarkTag N d L G base z=.injectiveShort ∨
        offThinOriginalMarkTag N d L G base z=.injectiveLong) ↔
      offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 ∧
        longInjectiveOriginalFullZeroAt N d G base z h := by
  let k := longInjectiveCommonCount z
  let l := z.2.1.1.length
  let r := z.2.1.2.length
  let T := liveProposals (physicalCompleteOffers N) G
  let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z h
  let U := offShortFormalPairSupport S hs J.t J.u J.ht J.hu
  have hRoot : z.1.1≤z.1.2 := by
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp h
    obtain ⟨⟨m,n⟩,_,rfl⟩ := mem_image.mp hz
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.le
  have hImpossible : J.sector J.third k (offThinRectangleCutoff L z)≠.injectiveDisjoint :=
    off_native_original_lift_no_injective_disjoint J J.third k _
  have hTag : offThinOriginalMarkTag N d L G base z=J.sector J.third k (offThinRectangleCutoff L z) := by
    unfold offThinOriginalMarkTag
    dsimp only
    rw [dite_eq_left h]; rfl
  let tag := J.sector J.third k (offThinRectangleCutoff L z)
  have hCases : (tag=.injectiveShort ∨ tag=.injectiveLong) ↔
      (tag=.injectiveShort ∨ tag=.injectiveLong ∨ tag=.injectiveDisjoint) := by
    simp [tag,hImpossible]
  rw [hTag,hCases]
  change (J.sector J.third k (offThinRectangleCutoff L z)=.injectiveShort ∨
    J.sector J.third k (offThinRectangleCutoff L z)=.injectiveLong ∨
    J.sector J.third k (offThinRectangleCutoff L z)=.injectiveDisjoint) ↔ _
  rw [off_thin_native_mark_sector_readout J hRoot L,off_thin_injective_or_iff]
  change decide (¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2)=false ∧
      U.card-(U.image S.φ).card=0 ↔ _ ∧ Set.InjOn S.φ ↑U
  simp only [decide_eq_false_iff_not,not_not,longInjective_full_zero_card_iff]

theorem off_thin_original_full_zero_short_long_iff
    (short : Bool) (N d L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    offThinOriginalMarkTag N d L G base z=(if short then .injectiveShort else .injectiveLong) ↔
      (offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 ∧
        longInjectiveOriginalFullZeroAt N d G base z h) ∧
        (if short then longInjectiveRawRect L z else ¬longInjectiveRawRect L z) := by
  let k := longInjectiveCommonCount z
  let l := z.2.1.1.length
  let r := z.2.1.2.length
  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z h
  let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
  have hRoot : z.1.1≤z.1.2 := by
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp h
    obtain ⟨⟨m,n⟩,_,rfl⟩ := mem_image.mp hz
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.le
  let Kind := offThinOriginalMarkTag N d L G base z
  have hClass := off_thin_original_full_zero_tag_iff N d L G base z h
  have hCase (hZ : Kind=.injectiveShort ∨ Kind=.injectiveLong) :
      Kind=(if longInjectiveRawRect L z then .injectiveShort else .injectiveLong) := by
    have hTag : Kind=J.sector J.third k (offThinRectangleCutoff L z) := by
      unfold Kind offThinOriginalMarkTag
      dsimp only
      rw [dite_eq_left h]; rfl
    have hNN := hClass.mp hZ
    have hInj : Set.InjOn C.φ ↑U := hNN.2
    have h0 := longInjective_full_zero_card_iff.mpr hInj
    let a := l-k
    let b := r-k
    have hRead := hTag.trans (off_thin_native_mark_sector_readout J hRoot L)
    change Kind = offSecondSector (decide (¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2))
      _ _ _ (U.card-(U.image C.φ).card) (a+b) (if a≤L ∧ b≤L then a+b+1 else 0) at hRead
    rw [h0,show decide (¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2)=false from
      decide_eq_false (not_not.mpr hNN.1)] at hRead
    have hCut (s e t : Bool) :
        let v := offSecondSector false s e t 0 (a+b) (if a≤L ∧ b≤L then a+b+1 else 0)
        (v=.injectiveShort ∨ v=.injectiveLong) →
        v=(if longInjectiveRawRect L z then .injectiveShort else .injectiveLong) := by
      intro v
      cases s
      · simp [v,offSecondSector]
      · by_cases hr : a≤L ∧ b≤L
        · simp [v,offSecondSector,hr,show longInjectiveRawRect L z from hr]
        · simp [v,offSecondSector,hr,show ¬longInjectiveRawRect L z from hr]
    rw [hRead] at hZ ⊢
    exact hCut _ _ _ hZ
  change Kind=(if short then .injectiveShort else .injectiveLong) ↔ _
  constructor
  · intro hK
    have hZ : Kind=.injectiveShort ∨ Kind=.injectiveLong := by
      cases short
      · exact Or.inr hK
      · exact Or.inl hK
    refine ⟨hClass.mp hZ,?_⟩
    rw [hCase hZ] at hK
    cases short <;> by_cases hR : longInjectiveRawRect L z <;> simp [hR] at hK ⊢
  · rintro ⟨hK,hR⟩
    rw [hCase (hClass.mpr hK)]
    cases short
    · exact ite_eq_right (show ¬longInjectiveRawRect L z from hR)
    · exact ite_eq_left (show longInjectiveRawRect L z from hR)

theorem off_thin_full_zero_select_readout (N d L J : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) (c : LongInjectiveZeroCell) (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinOriginalBank N d G) :
    let h := off_thin_original_bank_native N d G hG z hz
    offThinNativeFullZeroCellSelection N d L J G base c z ↔
      offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 ∧
      longInjectiveOriginalFullZeroAt N d G base z h ∧
      longInjectiveZeroCell L z=c ∧ degreeGateNativePositiveCount N d G z≤J := by
  intro h
  obtain ⟨he,_,hZ⟩ := (off_thin_original_bank_mem N d G z).mp hz
  have he' : z.1∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),List.mem_toFinset.mp he⟩
  unfold offThinNativeFullZeroCellSelection
  simp only [longInjectiveZeroCellSet,mem_filter,longInjective_original_fullZero_read]
  constructor
  · rintro ⟨⟨_,⟨_,hNe,hZ₀⟩,hC⟩,hJ⟩
    exact ⟨hNe,hZ₀,hC,hJ⟩
  · rintro ⟨hNe,hZ₀,hC,hJ⟩
    exact ⟨⟨Finset.mem_filter.mp he',⟨hZ,hNe,hZ₀⟩,hC⟩,hJ⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
