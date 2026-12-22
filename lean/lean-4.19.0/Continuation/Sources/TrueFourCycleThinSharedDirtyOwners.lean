module

public import TrueFourCycleThinOriginalSectorReadout
public import TrueFourCycleIndependentOffNativeSharedUnequalActualRoster
public import TrueFourCycleIndependentOffNativeMultipleRepeatEqualActualRoster
public import TrueFourCycleLongInjectiveFullZeroBank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_second_shared_dirty_iff (n s e t : Bool) (loss m cutoff : ℕ) :
    offSecondSector n s e t loss m cutoff=.sharedDirty ↔
      n=false ∧ s=true ∧ ((e=false ∧ 1≤loss) ∨ (e=true ∧ 2≤loss)) := by
  cases n
  · cases s
    · simp [offSecondSector]; split_ifs <;> simp
    · by_cases h0 : loss=0
      · subst loss
        simp [offSecondSector]; split_ifs <;> simp
      · cases e
        · simp [offSecondSector,h0]; omega
        · by_cases h1 : loss=1
          · subst loss
            simp [offSecondSector]; split_ifs <;> simp
          · simp [offSecondSector,h0,h1]; omega
  · simp [offSecondSector]

private theorem native_mark_sector_count_eq
    (N d l r k : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    z.2.1.1.length=l ∧ z.2.1.2.length=r ∧ longInjectiveCommonCount z=k := by
  obtain ⟨_,_,hl,hr,hk⟩ := longInjective_native_sector_unpack N d l r k G z hz
  exact ⟨hl,hr,longInjective_common_count_unique _ _ hk⟩

private theorem native_mark_sector_root_sorted
    (N d l r k : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) : z.1.1≤z.1.2 := by
  obtain ⟨e,he,h⟩ := mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,_,rfl⟩ := mem_image.mp h
  exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.le

theorem off_thin_shared_dirty_owner_partition
    (N d l r k L : ℕ) (G : Graph) (base : Offer) :
    let A := degreeGateNativeMarkedSector N d l r k G
    let P := offNativeSharedUnequalActualRoster N d l r k G base
    let Q := offNativeMultiEqualActualRoster N d l r k G base
    Disjoint P Q ∧ P∪Q=A.filter (fun z=>offThinOriginalMarkTag N d L G base z=.sharedDirty) := by
  intro A P Q
  have hP (z : DegreeGateHostMarkedObject) (h : z∈P) :
      degreeGateWordEnd z.1 z.2.1.1≠degreeGateWordEnd z.1 z.2.1.2 := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp ha).2.2.2.1
  have hQ (z : DegreeGateHostMarkedObject) (h : z∈Q) :
      degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2 := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp ha).2.2.2.1
  refine ⟨Finset.disjoint_left.mpr fun z hPz hQz=>(hP z hPz) (hQ z hQz),?_⟩
  ext z
  by_cases h : z∈A
  · let T := liveProposals (physicalCompleteOffers N) G
    let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let J := offNativeSelectedMarkLift N d l r k G base z h
    let U := offShortFormalPairSupport S hs J.t J.u J.ht J.hu
    let Same := degreeGateWordEnd z.1 z.2.1.1=degreeGateWordEnd z.1 z.2.1.2
    let Common := ∃ x,x∈offExposeEndpoints (degreeGateBirthParent J.t) ∧
      x∈offExposeEndpoints (degreeGateBirthParent J.u)
    let Fork := offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2
    let loss := U.card-(U.image S.φ).card
    have hLoss : ¬Set.InjOn S.φ (↑U : Set ℕ) ↔ 1≤loss := by
      rw [←longInjective_full_zero_card_iff]
      change ¬loss=0 ↔ _
      omega
    have hPM : z∈P ↔ Fork ∧ Common ∧ ¬Same ∧ 1≤loss := by
      constructor
      · intro hp
        obtain ⟨w,hw,hwz⟩ := mem_map.mp hp
        have he : w=(⟨z,h⟩ : A) := Subtype.ext hwz
        subst w
        have H := (mem_filter.mp hw).2
        exact ⟨H.1,H.2.1,H.2.2.1,hLoss.mp H.2.2.2⟩
      · intro H
        exact mem_map.mpr ⟨⟨z,h⟩,mem_filter.mpr
          ⟨mem_attach _ _,H.1,H.2.1,H.2.2.1,hLoss.mpr H.2.2.2⟩,rfl⟩
    have hQM : z∈Q ↔ Fork ∧ Common ∧ Same ∧ 2≤loss := by
      constructor
      · intro hp
        obtain ⟨w,hw,hwz⟩ := mem_map.mp hp
        have he : w=(⟨z,h⟩ : A) := Subtype.ext hwz
        subst w
        exact (mem_filter.mp hw).2
      · intro H
        exact mem_map.mpr ⟨⟨z,h⟩,mem_filter.mpr ⟨mem_attach _ _,H⟩,rfl⟩
    have hTag : offThinOriginalMarkTag N d L G base z=.sharedDirty ↔
        Fork ∧ Common ∧ ((¬Same ∧ 1≤loss) ∨ (Same ∧ 2≤loss)) := by
      obtain ⟨hL,hR,hK⟩ := native_mark_sector_count_eq N d l r k G z h
      have hTagEq : offThinOriginalMarkTag N d L G base z=
          J.sector J.third (longInjectiveCommonCount z) (offThinRectangleCutoff L z) := by
        unfold offThinOriginalMarkTag
        dsimp only
        rw [hL,hR,hK,dite_eq_left h]; rfl
      rw [hTagEq,off_thin_native_mark_sector_readout J (native_mark_sector_root_sorted N d l r k G z h) L,
        off_second_shared_dirty_iff]
      simp [Fork,Common,Same,loss,U,S,T]
    rw [Finset.mem_union,hPM,hQM,mem_filter,hTag]
    simp only [h,true_and]
    constructor
    · rintro (⟨hf,hc,hL⟩|⟨hf,hc,hR⟩)
      · exact ⟨hf,hc,Or.inl hL⟩
      · exact ⟨hf,hc,Or.inr hR⟩
    · rintro ⟨hf,hc,hL|hR⟩
      · exact Or.inl ⟨hf,hc,hL⟩
      · exact Or.inr ⟨hf,hc,hR⟩
  · have hP' : z∉P := by
      intro hz
      obtain ⟨w,_,rfl⟩ := mem_map.mp hz
      exact h w.property
    have hQ' : z∉Q := by
      intro hz
      obtain ⟨w,_,rfl⟩ := mem_map.mp hz
      exact h w.property
    simp [h,hP',hQ']

#print axioms off_thin_shared_dirty_owner_partition
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
