module

public import TrueFourCycleThinRepeatedPayment
public import TrueFourCycleThinOriginalPaintLoss
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private theorem off_thin_disjoint_dirty_iff (n s e t : Bool) (loss m cut : ℕ)
    (hDis : s=false → 1≤loss ∧ (e=true → 2≤loss)) :
    offSecondSector n s e t loss m cut=.disjointDirty ↔
      n=false ∧ s=false ∧ offNativeDisjointRepeatQuota e≤loss := by
  cases n
  · cases s
    · have h := (off_thin_native_disjoint_classification e t loss m cut
        (hDis rfl).1 (hDis rfl).2).2.2
      cases e <;> simpa [offNativeDisjointRepeatQuota] using h
    · simp [offSecondSector]; split_ifs <;> simp
  · simp [offSecondSector]

theorem off_thin_disjoint_dirty_owner_iff
    (N d L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    offThinOriginalMarkTag N d L G base z=.disjointDirty ↔
      (offThinRepeatedSelect false false N d G base z ∨ offThinRepeatedSelect false true N d G base z) ∧
        2≤degreeGateNativePositiveCount N d G z := by
  let k := longInjectiveCommonCount z
  let l := z.2.1.1.length
  let r := z.2.1.2.length
  let T := liveProposals (physicalCompleteOffers N) G
  let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z h
  let U := offShortFormalPairSupport S hs J.t J.u J.ht J.hu
  let C := degreeGateNativeMarkedSector N d l r k G
  let Fork := offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2
  let Common := ∃ x,x∈offExposeEndpoints (degreeGateBirthParent J.t) ∧
    x∈offExposeEndpoints (degreeGateBirthParent J.u)
  let Equal := degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2
  let loss := U.card-(U.image S.φ).card
  have hLoss : loss≤degreeGateNativePositiveCount N d G z :=
    off_thin_original_paint_loss_le_positive N d l r k G base z h
  have hRoot : z.1.1≤z.1.2 := by
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp h
    obtain ⟨⟨m,n⟩,_,rfl⟩ := mem_image.mp hz
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.le
  have hSelect (e : Bool) :
      offThinRepeatedSelect false e N d G base z ↔
      Fork ∧ ¬Common ∧ (if e then Equal else ¬Equal) ∧ offNativeDisjointRepeatQuota e≤loss := by
    unfold offThinRepeatedSelect offThinRepeatedRoster
    simp only [Bool.false_eq_true,ite_false,offNativeMultiDisjointActualRoster]
    constructor
    · intro hz
      obtain ⟨w,hw,he⟩ := mem_map.mp hz
      have hW : w=(⟨z,h⟩ : C) := Subtype.ext he
      subst w
      exact (mem_filter.mp hw).2
    · intro hz
      exact mem_map.mpr ⟨(⟨z,h⟩ : C), mem_filter.mpr ⟨mem_attach _ _,hz⟩,rfl⟩
  have hDis : decide Common=false → 1≤loss ∧ (decide Equal=true → 2≤loss) := by
    intro hc
    have hNo : ¬Common := of_decide_eq_false hc
    have hSep : Disjoint (offExposeEndpoints (degreeGateBirthParent J.t))
        (offExposeEndpoints (degreeGateBirthParent J.u)) :=
      Finset.disjoint_left.mpr fun x hx hy=>hNo ⟨x,hx,hy⟩
    have hPair := off_thin_native_disjoint_loss J hSep
    exact ⟨hPair.1,fun he=>hPair.2 ((off_thin_native_lift_focus_eq J hRoot).mpr
      (of_decide_eq_true he))⟩
  unfold offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left h]
  change J.sector J.third k (offThinRectangleCutoff L z)=.disjointDirty ↔ _
  rw [off_thin_native_mark_sector_readout J hRoot L,hSelect false,hSelect true]
  let Old := J.third∈U.image S.φ
  change offSecondSector (decide (¬Fork)) (decide Common) (decide Equal) (decide Old)
    loss _ _=.disjointDirty ↔ _
  rw [off_thin_disjoint_dirty_iff _ _ _ _ _ _ _ hDis]
  have hMatch : (decide (¬Fork)=false ∧ decide Common=false ∧
      offNativeDisjointRepeatQuota (decide Equal)≤loss) ↔
      (Fork ∧ ¬Common ∧ (if false then Equal else ¬Equal) ∧ offNativeDisjointRepeatQuota false≤loss) ∨
      (Fork ∧ ¬Common ∧ (if true then Equal else ¬Equal) ∧ offNativeDisjointRepeatQuota true≤loss) := by
    by_cases he : Equal <;> simp [he]
  have hq : 2≤offNativeDisjointRepeatQuota (decide Equal) := by
    cases decide Equal <;> decide
  exact ⟨fun h=>⟨hMatch.mp h,hq.trans (h.2.2.trans hLoss)⟩,fun h=>hMatch.mpr h.1⟩

#print axioms off_thin_disjoint_dirty_owner_iff
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
