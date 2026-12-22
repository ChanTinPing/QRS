module

public import CriticalQuerySeededReferenceLabelled
public import CriticalQuerySupercriticalWarningEmbedding
public import CriticalQueryActualLateNativeReferenceForestAtomPGWDecorated
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

def nativeOrdinalPrefixPairs (D : ForestPlantedOrdinalFrame) (seed : Finset (ℕ×ℕ)) :=
  symmetrizeOrderedPairs seed∪symmetrizeOrderedPairs D.parentPairs

def nativeOrdinalPrefixGraph (D : ForestPlantedOrdinalFrame) (seed : Finset (ℕ×ℕ)) :
    SimpleGraph (Fin D.known) where
  Adj a b := a≠b ∧ (a.val,b.val)∈nativeOrdinalPrefixPairs D seed
  symm := by
    constructor
    intro a b h
    refine ⟨h.1.symm,?_⟩
    have hm := h.2
    simp only [nativeOrdinalPrefixPairs,mem_union,native_pgw_symmetrized_mem] at hm ⊢
    tauto
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance (D : ForestPlantedOrdinalFrame) (seed : Finset (ℕ×ℕ)) :
    DecidableRel (nativeOrdinalPrefixGraph D seed).Adj :=
  fun a b=>inferInstanceAs (Decidable (a≠b ∧ (a.val,b.val)∈nativeOrdinalPrefixPairs D seed))

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_seeded_ordered_mem {U : Finset (Finset V)}
    (hC : ∀ e∈U,e.card=2) (u v : V) :
    (u,v)∈seededOrderedOf U ↔ u≠v∧({u,v}:Finset V)∈U := by
  simp only [seededOrderedOf,mem_biUnion,mem_filter,mem_product]
  constructor
  · rintro ⟨e,he,⟨hu,hv⟩,hne⟩
    refine ⟨hne,?_⟩
    have hs : ({u,v}:Finset V)⊆e := insert_subset hu (singleton_subset_iff.mpr hv)
    have hh : ({u,v}:Finset V).card=e.card := by rw [card_pair hne,hC e he]
    rwa [eq_of_subset_of_card_le hs hh.ge]
  · rintro ⟨hne,h⟩
    exact ⟨{u,v},h,⟨by simp,by simp⟩,hne⟩

set_option maxHeartbeats 2400000 in
omit [Fintype V] in
theorem native_seeded_ordinal_prefix_embedding
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (T W H : ℕ) (hW : R.card≤W+2) (x : Finset V→Bool) (d : V)
    (Z : Finset (Finset V)) (seed : Finset (ℕ×ℕ))
    (hZ : ∀ e∈Z,e.card=2 ∧ e⊆roots.toFinset)
    (hSeedIdx : ∀ e∈seed,e.1<roots.length∧e.2<roots.length)
    (hSeed : forestPlantedMapPairs roots d (symmetrizeOrderedPairs seed)=
      seededOrderedOf (Z.filter (fun e=>x e=true)))
    (hNo : ∀ e∈seededReferenceUnreadEdges R roots (seededReferenceCapGate T) H x Z,x e=false) :
    let g := seededReferenceCapGate (V:=V) T
    let S := (seededReferenceState R roots g x H).found
    let L := seededReferenceDiscovery R roots g x H
    let D := forestPlantedOrdinalFromTape roots.length W H
      (referenceGraphReportPath (seededReferenceCountStep R roots g W) H 0 x)
    ∃ f : Fin D.known↪V,
      f '' Set.univ = (S : Set V) ∧ (∀ a,f a=L.getD a.val d) ∧
      ∀ a b,(nativeOrdinalPrefixGraph D seed).Adj a b ↔ (referenceRosterGraph S x).Adj (f a) (f b) := by
  intro g S L D
  have hD : D=nativePGWFrame roots.length W
      (referenceGraphHistory (seededReferenceCountStep R roots g W) H x) :=
    seeded_reference_frame_from_graph_tape W roots.length _ H x
  obtain ⟨hN,hF,_,B,hB⟩ := seeded_reference_discovery_invariant R roots hRoots hND g x H
  obtain ⟨hLen,_,hOrd,hParent⟩ := seeded_reference_ordinal_parent_decode R roots hRoots hND T W hW x H d
  rw [←hD] at hLen hOrd hParent
  change D.known=L.length at hLen
  change L.Nodup at hN
  change L.toFinset=S at hF
  have hB' : L=roots++B := hB.symm

  have hParNe (e : V×V) (he : e∈forestPlantedMapPairs L d D.parentPairs) : e.1≠e.2 := by
    have hp : ({e.1,e.2}:Finset V)∈seededReferenceParentSet R roots g x H := by
      rw [←hParent]
      exact mem_image_of_mem _ he
    have ht := (seeded_reference_positive_exact_parent R roots hRoots hND g x H _).mpr hp
    have hh := (seeded_reference_positive_edge_discovered R (seededReferenceStart roots) x _ _ ht).1
    intro hEq
    have hn : ({e.1,e.2}:Finset V).card=1 := by simp [hEq]
    omega

  have hSeed' (e : ℕ×ℕ) (he : e∈symmetrizeOrderedPairs seed) : e.1<roots.length∧e.2<roots.length := by
    obtain ⟨a,b⟩ := e
    exact ((native_pgw_symmetrized_mem seed a b).mp he).elim
      (hSeedIdx _) (fun h=>(hSeedIdx _ h).symm)
  have hAll (e : ℕ×ℕ) (he : e∈nativeOrdinalPrefixPairs D seed) : e.1<D.known∧e.2<D.known := by
    rw [hLen]
    rcases mem_union.mp he with hs|hp
    · obtain ⟨hi,hj⟩ := hSeed' e hs
      rw [hB',List.length_append]
      exact ⟨hi.trans_le (Nat.le_add_right _ _),hj.trans_le (Nat.le_add_right _ _)⟩
    · obtain ⟨a,b⟩ := e
      exact ((native_pgw_symmetrized_mem D.parentPairs a b).mp hp).elim
        (hOrd _) (fun h=>(hOrd _ h).symm)
  have hPairs : forestPlantedMapPairs L d (nativeOrdinalPrefixPairs D seed)=
      seededOrderedOf (seededReferenceInducedEdges R roots g H x) := by
    unfold nativeOrdinalPrefixPairs forestPlantedMapPairs
    rw [image_union,image_pair_labels_symmetrize _ D.parentPairs]
    change forestPlantedMapPairs L d (symmetrizeOrderedPairs seed)∪
      symmetrizeOrderedPairs (forestPlantedMapPairs L d D.parentPairs)=_
    rw [←seeded_ordered_unorder _ hParNe,hParent,
      seeded_reference_induced_edges_exact R roots hRoots hND g H x Z hZ hNo,seeded_ordered_union]
    rw [hB',forest_planted_ordinal_extend_old roots B d _ hSeed',hSeed]
  let f : Fin D.known↪V := ⟨fun i=>L.getD i.val d,fun i j hij=>by
    have hi : i.val<L.length := hLen ▸ i.isLt
    have hj : j.val<L.length := hLen ▸ j.isLt
    have he : L.getD (⟨i.val,hi⟩ : Fin L.length).val d=L.getD (⟨j.val,hj⟩ : Fin L.length).val d := hij
    exact Fin.ext (congrArg (fun i : Fin L.length=>i.val) (getD_fin_of_nodup_injective L d hN he))⟩
  have hFf (i : Fin D.known) : f i∈S := by
    rw [←hF]
    apply List.mem_toFinset.mpr
    change L.getD i.val d∈L
    have hi : i.val<L.length := hLen ▸ i.isLt
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  refine ⟨f,?_,fun _=>rfl,?_⟩
  · ext u
    constructor
    · rintro ⟨a,_,rfl⟩
      exact hFf a
    · intro hu
      have hu' : u∈L := List.mem_toFinset.mp (hF.symm ▸ hu)
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hu'
      refine ⟨⟨i,hLen.symm ▸ hi⟩,Set.mem_univ _,?_⟩
      change L.getD i d=u
      rwa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  · intro a b
    have hMem : (a.val,b.val)∈nativeOrdinalPrefixPairs D seed ↔
        (f a,f b)∈forestPlantedMapPairs L d (nativeOrdinalPrefixPairs D seed) := by
      constructor
      · intro hm
        exact mem_image_of_mem _ hm
      · intro hm
        obtain ⟨⟨i,j⟩,hE,he⟩ := mem_image.mp hm
        have hi := (hAll (i,j) hE).1
        have hj := (hAll (i,j) hE).2
        have h₁ : f ⟨i,hi⟩=f a := congrArg Prod.fst he
        have h₂ : f ⟨j,hj⟩=f b := congrArg Prod.snd he
        have h₁' : i=a.val := congrArg Fin.val (f.injective h₁)
        have h₂' : j=b.val := congrArg Fin.val (f.injective h₂)
        rwa [h₁',h₂'] at hE
    have hCard (e : Finset V) (he : e∈seededReferenceInducedEdges R roots g H x) : e.card=2 :=
      (mem_powersetCard.mp (mem_filter.mp he).1).2
    rw [hPairs,native_seeded_ordered_mem hCard] at hMem
    constructor
    · intro h
      obtain ⟨hne,hE⟩ := hMem.mp h.2
      exact ⟨hFf a,hFf b,hne,(mem_filter.mp hE).2⟩
    · intro h
      refine ⟨fun he=>h.2.2.1 (congrArg f he),hMem.mpr ⟨h.2.2.1,?_⟩⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset (hFf a) (singleton_subset_iff.mpr (hFf b)),card_pair h.2.2.1⟩,h.2.2.2⟩

#print axioms native_seeded_ordinal_prefix_embedding
end
end JSP960.CriticalQuery.FixedSample

