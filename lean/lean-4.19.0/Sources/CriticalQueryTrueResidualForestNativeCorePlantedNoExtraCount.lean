module

public import CriticalQueryTrueResidualForestNativeCorePlantedClosedDecoder
public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalEdgeCount
@[expose] public section

/-! Cardinality-based no-extra-edge test. A planted root packet with
two directed ring incidences per root plus a closed unicyclic
edge-count upper bound forces equality of literal decoded adjacency. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_planted_map_pairs_card_of_bounded_nodup
    (L : List V) (d : V) (hL : L.Nodup) (E : Finset (ℕ×ℕ))
    (hE : ∀ e∈E,e.1<L.length∧e.2<L.length) :
    (forestPlantedMapPairs L d E).card=E.card := by
  unfold forestPlantedMapPairs
  apply card_image_of_injOn
  intro a ha b hb he
  obtain ⟨ha1,ha2⟩:=hE a ha
  obtain ⟨hb1,hb2⟩:=hE b hb
  have hInject := getD_fin_of_nodup_injective L d hL
  have h1 : (⟨a.1,ha1⟩ : Fin L.length)=⟨b.1,hb1⟩ := hInject (congrArg Prod.fst he)
  have h2 : (⟨a.2,ha2⟩ : Fin L.length)=⟨b.2,hb2⟩ := hInject (congrArg Prod.snd he)
  exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)

omit [Fintype V] in
theorem forest_planted_map_pairs_support
    (L : List V) (d : V) (E : Finset (ℕ×ℕ))
    (hE : ∀ e∈E,e.1<L.length∧e.2<L.length) (p : V×V)
    (hp : p∈forestPlantedMapPairs L d E) : p.1∈L.toFinset∧p.2∈L.toFinset := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨h1,h2⟩ := hE e he
  constructor <;> apply List.mem_toFinset.mpr
  · change L.getD e.1 d∈L
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1,Option.getD_some]
    exact List.getElem_mem h1
  · change L.getD e.2 d∈L
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h2,Option.getD_some]
    exact List.getElem_mem h2

set_option maxHeartbeats 2200000 in
theorem forest_planted_closed_no_extra_from_edge_count
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    (K : List V) (d : V) (W : ℕ) (hStart : active T.state.queue=K) (hEmpty : T.state.processed=∅)
    (hI : liveInvariant G S T.state) (hQ : T.quota=(S∩T.state.unseen).card)
    (hCap : ∀ x,(neighbors G x).card≤W+2)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h)
    (hClosed : active (canonicalHistory G T h).state.queue=[])
    (hRing : (literalInducedPairs G K.toFinset).card=2*K.length)
    (hBound : (literalInducedPairs G (canonicalHistory G T h).state.processed).card≤
        2*(canonicalHistory G T h).state.processed.card) :
    literalInducedPairs G (canonicalHistory G T h).state.processed=
      literalInducedPairs G K.toFinset∪
        symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h) := by
  let L := forestPlantedHistoryBirths K h
  let D := forestPlantedHistoryFrame K.length W h
  let F := canonicalHistory G T h
  let E₀ := literalInducedPairs G K.toFinset
  let E := D.parentPairs
  let R := forestPlantedSeedOrdinalPairs K d E₀
  let C := R∪symmetrizeOrderedPairs E
  obtain ⟨hLen,_,_,hNo,hSites,hEdges,hParent⟩ :=
    forest_planted_ordinal_eager_history G T S K d W hStart hEmpty hI hQ hCap hh
  have hGood := forest_planted_actual_ordinal_parent_good G T S K d W hStart hEmpty hI hQ hCap hh
  change ForestPlantedOrdinalParentGood K.length D at hGood
  obtain ⟨hKK,hEcard,hShape⟩ := hGood
  change D.known=L.length at hLen
  change active F.state.queue=[] at hClosed
  change L.toFinset=F.state.processed∪oldActive F.state at hSites
  simp only [oldActive,hClosed,List.toFinset_nil,union_empty] at hSites
  have hSize : F.state.processed.card=D.known := by
    rw [←hSites,List.toFinset_card_of_nodup hNo,←hLen]
  have hS (e : ℕ×ℕ) (he : e∈R) : e.1<K.length∧e.2<K.length := by
    have h := mem_product.mp (mem_filter.mp he).1
    exact ⟨mem_range.mp h.1,mem_range.mp h.2⟩
  have hE (e : ℕ×ℕ) (he : e∈E) : e.1<L.length∧e.2<L.length := by
    rw [←hLen]
    exact hEdges e he
  have hRB (e : ℕ×ℕ) (he : e∈R) : e.1<L.length∧e.2<L.length := by
    rw [←hLen]
    exact ⟨(hS e he).1.trans_le hKK,(hS e he).2.trans_le hKK⟩
  have hCB (e : ℕ×ℕ) (he : e∈C) : e.1<L.length∧e.2<L.length := by
    rcases mem_union.mp he with h|h
    · exact hRB e h
    · rcases mem_union.mp h with h|h
      · exact hE e h
      · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
        exact And.symm (hE f hf)
  have hDis : Disjoint E (E.image Prod.swap) := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨f,hf,rfl⟩:=mem_image.mp h
    exact (Nat.not_lt_of_ge (hShape f hf).1.le) (hShape f.swap he).1
  have hRE : Disjoint R (symmetrizeOrderedPairs E) := by
    apply disjoint_left.mpr
    intro e he h
    rcases mem_union.mp h with h|h
    · exact (Nat.not_lt_of_ge (hShape e h).2.1) (hS e he).2
    · obtain ⟨f,hf,rfl⟩:=mem_image.mp h
      exact (Nat.not_lt_of_ge (hShape f hf).2.1) (hS f.swap he).1
  have hSeed (p : V×V) (hp : p∈E₀) : p.1∈K∧p.2∈K := by
    have h := mem_product.mp (mem_filter.mp hp).1
    simpa only [List.mem_toFinset] using h
  obtain ⟨B,hB⟩ := forest_planted_history_births_append K h
  change L=K++B at hB
  have hRC : forestPlantedMapPairs L d R=E₀ := by
    rw [hB,forest_planted_ordinal_extend_old K B d R hS]
    exact forest_planted_seed_ordinal_pairs_exact K d E₀ hSeed
  have hCr : C.card=2*D.known := by
    have hRcard : R.card=E₀.card := by
      rw [←hRC,forest_planted_map_pairs_card_of_bounded_nodup L d hNo R hRB]
    change (R∪symmetrizeOrderedPairs E).card=_
    rw [card_union_of_disjoint hRE]
    unfold symmetrizeOrderedPairs
    rw [card_union_of_disjoint hDis,card_image_of_injective _ Prod.swap_injective,hRcard]
    change E₀.card+(D.parentPairs.card+D.parentPairs.card)=_
    rw [show E₀.card=2*K.length from hRing,hEcard]
    omega
  have hMC : forestPlantedMapPairs L d C=
      E₀∪symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h) := by
    change (R∪symmetrizeOrderedPairs E).image (Prod.map (fun i=>L.getD i d) (fun i=>L.getD i d))=_
    rw [image_union,image_pair_labels_symmetrize]
    exact congrArg₂ (·∪·) hRC (congrArg symmetrizeOrderedPairs hParent)
  have hSub : forestPlantedMapPairs L d C⊆literalInducedPairs G F.state.processed := by
    intro e he
    have hUV := forest_planted_map_pairs_support L d C hCB e he
    rw [hSites] at hUV
    apply mem_filter.mpr
    refine ⟨mem_product.mpr hUV,?_⟩
    rw [hMC] at he
    rcases mem_union.mp he with he|he
    · exact (mem_filter.mp he).2
    · rcases mem_union.mp he with he|he
      · exact forest_planted_actual_parent_edges_are_adjacent G T S hh e he
      · obtain ⟨f,hf,rfl⟩:=mem_image.mp he
        exact (forest_planted_actual_parent_edges_are_adjacent G T S hh f hf).symm
  have hc : (literalInducedPairs G F.state.processed).card≤(forestPlantedMapPairs L d C).card := by
    rw [forest_planted_map_pairs_card_of_bounded_nodup L d hNo C hCB,hCr,←hSize]
    exact hBound
  exact (eq_of_subset_of_card_le hSub hc).symm.trans hMC

#print axioms forest_planted_closed_no_extra_from_edge_count
end
end JSP960.CriticalQuery.FixedSample
