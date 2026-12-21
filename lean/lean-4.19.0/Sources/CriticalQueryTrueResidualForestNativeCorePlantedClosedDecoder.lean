module

public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalEager
public import CriticalQueryTrueResidualForestNativeCorePlantedUniformPlacement
public import CriticalQueryActualLateFiniteOrdinalEdges
@[expose] public section

/-! The clean closed decorated-core graph has a deterministic count-tape
readout. The packet supplies root-ring edges; the tape supplies every
parent edge. Non-parent edges outside the packet are explicitly excluded. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def forestPlantedSeedOrdinalPairs (K : List V) (d : V) (E : Finset (V×V)) :
    Finset (ℕ×ℕ) :=
  (range K.length×ˢrange K.length).filter (fun e=>(K.getD e.1 d,K.getD e.2 d)∈E)

def forestPlantedDecoratedOrdinalPairs (R : Finset (ℕ×ℕ))
    (D : ForestPlantedOrdinalFrame) : Finset (Fin D.known×Fin D.known) :=
  finiteOrdinalPairs D.known (R∪symmetrizeOrderedPairs D.parentPairs)

omit [Fintype V] in
theorem forest_planted_seed_ordinal_pairs_exact (K : List V) (d : V) (E : Finset (V×V))
    (hE : ∀ e∈E,e.1∈K∧e.2∈K) :
    forestPlantedMapPairs K d (forestPlantedSeedOrdinalPairs K d E)=E := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨e,he,rfl⟩:=mem_image.mp ha
    exact (mem_filter.mp he).2
  · intro ha
    obtain ⟨h1,h2⟩:=hE a ha
    obtain ⟨i,hi,hi'⟩:=List.mem_iff_getElem.mp h1
    obtain ⟨j,hj,hj'⟩:=List.mem_iff_getElem.mp h2
    have hEq : Prod.map (fun i=>K.getD i d) (fun i=>K.getD i d) (i,j)=a := by
      apply Prod.ext
      · simp only [Prod.map_apply,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
          Option.getD_some,hi']
      · simp only [Prod.map_apply,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
          Option.getD_some,hj']
    refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,?_⟩,hEq⟩
    change Prod.map (fun i=>K.getD i d) (fun i=>K.getD i d) (i,j)∈E
    rwa [hEq]

omit [Fintype V] [DecidableEq V] in
theorem forest_planted_history_births_append (K : List V) (h : List (Arrival (V:=V))) :
    ∃ L,forestPlantedHistoryBirths K h=K++L := ⟨_,rfl⟩

set_option maxHeartbeats 1800000 in
theorem forest_planted_clean_closed_decoration_decode
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    (K : List V) (d : V) (W : ℕ) (hStart : active T.state.queue=K) (hEmpty : T.state.processed=∅)
    (hI : liveInvariant G S T.state) (hQ : T.quota=(S∩T.state.unseen).card)
    (hCap : ∀ x,(neighbors G x).card≤W+2)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h)
    (hClosed : active (canonicalHistory G T h).state.queue=[])
    (E₀ : Finset (V×V)) (hSeed : ∀ e∈E₀,e.1∈K∧e.2∈K)
    (hClean : literalInducedPairs G (canonicalHistory G T h).state.processed=
      E₀∪symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h)) :
    let L := forestPlantedHistoryBirths K h
    let D := forestPlantedHistoryFrame K.length W h
    let F := canonicalHistory G T h
    L.Nodup ∧ L.toFinset=F.state.processed ∧ D.known=L.length ∧
    (forestPlantedDecoratedOrdinalPairs (forestPlantedSeedOrdinalPairs K d E₀) D).image
      (Prod.map (fun i=>L.getD i.val d) (fun i=>L.getD i.val d))=literalInducedPairs G F.state.processed := by
  intro L D F
  obtain ⟨hLen,_,_,hNo,hSites,hOrd,hParent⟩ :=
    forest_planted_ordinal_eager_history G T S K d W hStart hEmpty hI hQ hCap hh
  change D.known=L.length at hLen
  change L.Nodup at hNo
  change L.toFinset=F.state.processed∪oldActive F.state at hSites
  change ∀ e∈D.parentPairs,e.1<D.known∧e.2<D.known at hOrd
  change active F.state.queue=[] at hClosed
  have hS : L.toFinset=F.state.processed := by simpa only [oldActive,hClosed,List.toFinset_nil,union_empty] using hSites
  change forestPlantedMapPairs L d D.parentPairs=forestPlantedHistoryParentPairs G T h at hParent
  refine ⟨hNo,hS,hLen,?_⟩
  let R := forestPlantedSeedOrdinalPairs K d E₀
  have hR (e : ℕ×ℕ) (he : e∈R) : e.1<K.length∧e.2<K.length := by
    have h := mem_product.mp ((mem_filter.mp he).1)
    exact ⟨mem_range.mp h.1,mem_range.mp h.2⟩
  obtain ⟨B,hB⟩ := forest_planted_history_births_append K h
  change L=K++B at hB
  have hKK : K.length≤D.known := by rw [hLen,hB,List.length_append]; omega
  have hAll (e : ℕ×ℕ) (he : e∈R∪symmetrizeOrderedPairs D.parentPairs) :
      e.1<D.known∧e.2<D.known := by
    rcases mem_union.mp he with he|he
    · obtain ⟨a,b⟩ := hR e he
      exact ⟨a.trans_le hKK,b.trans_le hKK⟩
    · rcases mem_union.mp he with he|he
      · exact hOrd e he
      · obtain ⟨f,hf,rfl⟩ := mem_image.mp he
        exact And.symm (hOrd f hf)
  have hRE : forestPlantedMapPairs L d R=E₀ := by
    rw [hB,forest_planted_ordinal_extend_old K B d R hR]
    exact forest_planted_seed_ordinal_pairs_exact K d E₀ hSeed
  change ((finiteOrdinalPairs D.known (R∪symmetrizeOrderedPairs D.parentPairs)).image
    (Prod.map (fun i=>L.getD i.val d) (fun i=>L.getD i.val d)))=_
  rw [finite_ordinal_pairs_exact_image D.known _ (fun i=>L.getD i d) hAll,image_union,image_pair_labels_symmetrize]
  change forestPlantedMapPairs L d R∪symmetrizeOrderedPairs
    (forestPlantedMapPairs L d D.parentPairs)=literalInducedPairs G F.state.processed
  change literalInducedPairs G F.state.processed=E₀∪
    symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h) at hClean
  rw [hRE,hParent,hClean]

#print axioms forest_planted_clean_closed_decoration_decode
end
end JSP960.CriticalQuery.FixedSample
