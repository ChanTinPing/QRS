module

public import TrueFourCycleThinMinimalDisjointPayment
public import TrueFourCycleThinOriginalPaintLoss
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def offThinMinimalDisjointTag (equal : Bool) : OffSecondSector :=
  if equal then .disjointTwo else .disjointOne

private theorem off_thin_minimal_membership
    (equal : Bool) (N d : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    (offThinMinimalDisjointSelect false equal N d G base z ∨
      offThinMinimalDisjointSelect true equal N d G base z) ↔
      offNativeMinimalDisjointPred equal N d z.2.1.1.length z.2.1.2.length
        (longInjectiveCommonCount z) G base ⟨z,h⟩ := by
  unfold offThinMinimalDisjointSelect offNativeMinimalDisjointSideRoster
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [←mem_union,(off_native_minimal_disjoint_roster_partition equal N d _ _ _ G base).2]
  constructor
  · intro hz
    obtain ⟨w,hw,he⟩ := mem_map.mp hz
    have hW : w=(⟨z,h⟩ : {y // y∈degreeGateNativeMarkedSector N d z.2.1.1.length
        z.2.1.2.length (longInjectiveCommonCount z) G}) := Subtype.ext he
    subst w
    exact (mem_filter.mp hw).2
  · intro hP
    exact mem_map.mpr ⟨⟨z,h⟩,mem_filter.mpr ⟨mem_attach _ _,hP⟩,rfl⟩

private theorem off_thin_minimal_sector_iff
    (n s e t b : Bool) (loss m cut : ℕ) :
    offSecondSector n s e t loss m cut=offThinMinimalDisjointTag b ↔
      n=false ∧ s=false ∧ e=b ∧ loss=offNativeMinimalRepeatQuota b := by
  cases n
  · cases s
    · by_cases hz : loss=0
      · subst loss
        cases b <;> simp [offSecondSector,offThinMinimalDisjointTag,offNativeMinimalRepeatQuota]
      · cases e <;> cases b <;>
          simp [offSecondSector,offThinMinimalDisjointTag,offNativeMinimalRepeatQuota,hz] <;>
            split_ifs <;> simp_all
    · cases b <;> simp [offSecondSector,offThinMinimalDisjointTag] <;> split_ifs <;> simp
  · cases b <;> simp [offSecondSector,offThinMinimalDisjointTag]

theorem off_thin_original_minimal_disjoint_roster_iff
    (equal : Bool) (N d L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    offThinOriginalMarkTag N d L G base z=offThinMinimalDisjointTag equal ↔
      (offThinMinimalDisjointSelect false equal N d G base z ∨
        offThinMinimalDisjointSelect true equal N d G base z) ∧
        1≤degreeGateNativePositiveCount N d G z := by
  let k := longInjectiveCommonCount z
  let l := z.2.1.1.length
  let r := z.2.1.2.length
  let T := liveProposals (physicalCompleteOffers N) G
  let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let J := offNativeSelectedMarkLift N d l r k G base z h
  let U := offShortFormalPairSupport S hs J.t J.u J.ht J.hu
  let loss := U.card-(U.image S.φ).card
  have hLoss : loss≤degreeGateNativePositiveCount N d G z :=
    off_thin_original_paint_loss_le_positive N d l r k G base z h
  have hRoot : z.1.1≤z.1.2 := by
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp h
    obtain ⟨⟨m,n⟩,_,rfl⟩ := mem_image.mp hz
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.le
  rw [off_thin_minimal_membership equal N d G base z h]
  unfold offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left h]
  change J.sector J.third k (offThinRectangleCutoff L z)=offThinMinimalDisjointTag equal ↔ _
  rw [off_thin_native_mark_sector_readout J hRoot L]
  unfold offNativeMinimalDisjointPred
  let Fork := offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2
  let Same := degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2
  let Common := ∃ x,x∈offExposeEndpoints (degreeGateBirthParent J.t) ∧
    x∈offExposeEndpoints (degreeGateBirthParent J.u)
  let Old := J.third∈U.image S.φ
  change offSecondSector (decide (¬Fork)) (decide Common) (decide Same) (decide Old)
      loss _ _=offThinMinimalDisjointTag equal ↔
    (Fork ∧ ¬Common ∧ (if equal then Same else ¬Same) ∧ loss=offNativeMinimalRepeatQuota equal) ∧ _
  rw [off_thin_minimal_sector_iff]
  have hp : 1≤offNativeMinimalRepeatQuota equal := by cases equal <;> decide
  have hMatch : (decide (¬Fork)=false ∧ decide Common=false ∧ decide Same=equal ∧
      loss=offNativeMinimalRepeatQuota equal) ↔
      Fork ∧ ¬Common ∧ (if equal then Same else ¬Same) ∧ loss=offNativeMinimalRepeatQuota equal := by
    cases equal <;> simp
  exact hMatch.trans ⟨fun h=>⟨h,hp.trans (h.2.2.2.symm.le.trans hLoss)⟩,And.left⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
