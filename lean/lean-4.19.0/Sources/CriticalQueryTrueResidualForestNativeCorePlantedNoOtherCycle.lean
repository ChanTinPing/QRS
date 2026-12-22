module

public import CriticalQueryTrueResidualForestNativeCoreNoOtherCycle
public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalEdgeCount
public import CriticalQueryTrueResidualForestNativeCorePlantedClosedDecoder
@[expose] public section

/-! The actual eager birth tape supplies the older-neighbour invariant:
old targets are below the former known count; each row has distinct
newborn targets at or above that count. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section

def ForestPlantedParentUnique (D : ForestPlantedOrdinalFrame) : Prop :=
  ∀ a b : ℕ×ℕ,a∈D.parentPairs→b∈D.parentPairs→a.2=b.2→a.1=b.1

theorem forest_planted_parent_unique_step
    (s : ℕ) (D : ForestPlantedOrdinalFrame) (c : Option ℕ)
    (h : ForestPlantedOrdinalParentGood s D) (hu : ForestPlantedParentUnique D) :
    ForestPlantedParentUnique (D.step c) := by
  cases c with
  | none => exact hu
  | some c =>
    let f := fun j : ℕ=>(D.processed,D.known+j)
    intro a b ha hb hab
    change a∈D.parentPairs∪(range c).image f at ha
    change b∈D.parentPairs∪(range c).image f at hb
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hu _ _ ha hb hab
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      have hh := (h.2.2 a ha).2.2
      dsimp [f] at hab
      omega
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      have hh := (h.2.2 b hb).2.2
      dsimp [f] at hab
      omega
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2200000 in
theorem forest_planted_actual_parent_unique
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    (K : List V) (d : V) (W : ℕ) (hStart : active T.state.queue=K) (hEmpty : T.state.processed=∅)
    (hI : liveInvariant G S T.state) (hQ : T.quota=(S∩T.state.unseen).card)
    (hCap : ∀ x,(neighbors G x).card≤W+2)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h) :
    ForestPlantedParentUnique (forestPlantedHistoryFrame K.length W h) := by
  induction hh with
  | nil => simp [forestPlantedHistoryFrame,forestPlantedOrdinalDecode,
      ForestPlantedOrdinalFrame.empty,ForestPlantedParentUnique]
  | @step h hh ih =>
    rw [forest_planted_history_frame_snoc]
    exact forest_planted_parent_unique_step K.length _ _
      (forest_planted_actual_ordinal_parent_good G T S K d W hStart hEmpty hI hQ hCap hh) ih

omit [Fintype V] in
private theorem forest_getD_rank (L : List V) (d : V) (hL : L.Nodup) (i : ℕ) (hi : i<L.length) :
    L.idxOf (L.getD i d)=i := by
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    using List.Nodup.idxOf_getElem hL i hi

set_option maxHeartbeats 2600000 in
theorem forest_planted_clean_closed_no_other_core
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    (K : List V) (d : V) (W : ℕ) (hStart : active T.state.queue=K) (hEmpty : T.state.processed=∅)
    (hI : liveInvariant G S T.state) (hQ : T.quota=(S∩T.state.unseen).card)
    (hCap : ∀ x,(neighbors G x).card≤W+2)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h)
    (hClosed : active (canonicalHistory G T h).state.queue=[])
    (E₀ : Finset (V×V)) (hSeed : ∀ e∈E₀,e.1∈K∧e.2∈K)
    (hClean : literalInducedPairs G (canonicalHistory G T h).state.processed=
      E₀∪symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h))
    (B : Finset (Finset V)) (hB : B.biUnion id=K.toFinset)
    (hCore : ∀ C∈B,forestChordlessCycleSupport G C)
    (hCross : ∀ A∈B,∀ C∈B,A≠C→∀ x∈A,∀ y∈C,¬G.Adj x y)
    (n : Finset ℕ) :
    ∀ D∈forestCoreCatalogLengths G n,D⊆(canonicalHistory G T h).state.processed→D∈B := by
  classical
  let P := (canonicalHistory G T h).state.processed
  let L := forestPlantedHistoryBirths K h
  let J := forestPlantedHistoryFrame K.length W h
  obtain ⟨hLen,_,_,hNo,hSites,_,hParent⟩ :=
    forest_planted_ordinal_eager_history G T S K d W hStart hEmpty hI hQ hCap hh
  change J.known=L.length at hLen
  change L.Nodup at hNo
  change L.toFinset=P∪oldActive (canonicalHistory G T h).state at hSites
  change forestPlantedMapPairs L d J.parentPairs=forestPlantedHistoryParentPairs G T h at hParent
  have hP : L.toFinset=P := by simpa only [oldActive,hClosed,List.toFinset_nil,union_empty] using hSites
  obtain ⟨X,hX⟩ := forest_planted_history_births_append K h
  change L=K++X at hX
  have hRank (x : V) (_hx : x∈P) : x∈K.toFinset ↔ L.idxOf x<K.length := by
    rw [List.mem_toFinset,hX]
    constructor
    · intro hx
      rw [List.idxOf_append_of_mem hx]
      exact List.idxOf_lt_length_iff.mpr hx
    · intro hi
      by_contra h
      rw [List.idxOf_append_of_notMem h] at hi
      omega
  have hGood : ForestPlantedOrdinalParentGood K.length J :=
    forest_planted_actual_ordinal_parent_good G T S K d W hStart hEmpty hI hQ hCap hh
  have hu : ForestPlantedParentUnique J :=
    forest_planted_actual_parent_unique G T S K d W hStart hEmpty hI hQ hCap hh
  have hOlder (x z : V) (hx : x∈P) (hz : z∈P) (hn : x∉K.toFinset)
      (hAdj : G.Adj x z) (hOrder : L.idxOf z≤L.idxOf x) :
      ∃ a∈J.parentPairs,L.getD a.1 d=z ∧ a.2=L.idxOf x := by
    have hm : (x,z)∈literalInducedPairs G P := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,hAdj⟩
    change literalInducedPairs G P=E₀∪symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h) at hClean
    rw [hClean,←hParent] at hm
    rcases mem_union.mp hm with hm|hm
    · exact (hn (List.mem_toFinset.mpr (hSeed _ hm).1)).elim
    · rcases mem_union.mp hm with hm|hm
      · obtain ⟨a,ha,he⟩ := mem_image.mp hm
        have hn1 : a.1<a.2 := (hGood.2.2 a ha).1
        have hn2 : a.2<L.length := hLen ▸ (hGood.2.2 a ha).2.2
        have e1 : L.getD a.1 d=x := congrArg Prod.fst he
        have e2 : L.getD a.2 d=z := congrArg Prod.snd he
        rw [←e1,←e2,forest_getD_rank L d hNo _ (hn1.trans hn2),forest_getD_rank L d hNo _ hn2] at hOrder
        omega
      · obtain ⟨a,ha,he⟩ := mem_image.mp hm
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        have hb2 : b.2<L.length := hLen ▸ (hGood.2.2 b hb).2.2
        have e1 : L.getD b.1 d=z := congrArg Prod.snd he
        have e2 : L.getD b.2 d=x := congrArg Prod.fst he
        exact ⟨b,hb,e1,by rw [←e2,forest_getD_rank L d hNo _ hb2]⟩
  intro C hC hSub
  have hCo : forestChordlessCycleSupport G C := (mem_filter.mp hC).2.2
  have hc := forest_chordless_cycle_support_older_unique G C P hSub hCo K.toFinset
    (fun x=>L.idxOf x) K.length hRank ?_
  · exact forest_chordless_cycle_disjoint_packet G B C hCo (hB ▸ hc) hCore hCross
  · intro x hx hn a ha b hb ha' hb' hra hrb
    obtain ⟨ea,hea,ra,rxa⟩ := hOlder x a hx ha hn ha' hra
    obtain ⟨eb,heb,rb,rxb⟩ := hOlder x b hx hb hn hb' hrb
    rw [←ra,←rb,hu ea eb hea heb (rxa.trans rxb.symm)]

#print axioms forest_planted_actual_parent_unique
#print axioms forest_planted_clean_closed_no_other_core
end
end JSP960.CriticalQuery.FixedSample

