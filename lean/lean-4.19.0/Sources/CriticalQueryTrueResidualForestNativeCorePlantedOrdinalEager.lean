module

public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalDecoder
public import CriticalQueryTrueResidualForestNativeCorePlantedFinish
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def forestPlantedAnswerBirths (a : Arrival (V:=V)) : List V :=
  match a with
  | some (.inl H)=>H.toList
  | _=>[]

omit [Fintype V] in
def forestPlantedHistoryBirths (K : List V) (h : List (Arrival (V:=V))) : List V :=
  K++h.reverse.flatMap forestPlantedAnswerBirths

omit [Fintype V] in
def forestPlantedHistoryFrame (s W : ℕ) (h : List (Arrival (V:=V))) :=
  forestPlantedOrdinalDecode s (h.reverse.map ((Option.map Fin.val) ∘ forestPlantedArrivalCount W))

omit [Fintype V] in
def forestPlantedHistoryParentPairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) : List (Arrival (V:=V))→Finset (V×V)
  | []=>∅
  | a::h =>
    forestPlantedHistoryParentPairs G T h ∪
      (match (canonicalHistory G T h).state.queue.current,a with
      | x::_,some (.inl B)=>forestPlantedPhysicalParentRow x B
      | _,_=>∅)

omit [Fintype V] [DecidableEq V] in
theorem forest_planted_history_frame_snoc (s W : ℕ) (h : List (Arrival (V:=V)))
    (a : Arrival (V:=V)) :
    forestPlantedHistoryFrame s W (a::h)=
      (forestPlantedHistoryFrame s W h).step ((forestPlantedArrivalCount W a).map Fin.val) := by
  simp [forestPlantedHistoryFrame,forestPlantedOrdinalDecode,List.reverse_cons,List.foldl_append]

omit [Fintype V] [DecidableEq V] in
theorem forest_planted_history_births_snoc (K : List V) (h : List (Arrival (V:=V)))
    (a : Arrival (V:=V)) :
    forestPlantedHistoryBirths K (a::h)=
      forestPlantedHistoryBirths K h++forestPlantedAnswerBirths a := by
  simp [forestPlantedHistoryBirths,List.reverse_cons,List.append_assoc]

set_option maxHeartbeats 2500000 in
theorem forest_planted_ordinal_eager_history
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S : Finset V)
    (K : List V) (d : V) (W : ℕ) (hStart : active T.state.queue=K) (hEmpty : T.state.processed=∅)
    (hI : liveInvariant G S T.state) (hQ : T.quota=(S∩T.state.unseen).card)
    (hCap : ∀ x,(neighbors G x).card≤W+2)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h) :
    let L := forestPlantedHistoryBirths K h
    let D := forestPlantedHistoryFrame K.length W h
    let F := canonicalHistory G T h
    D.known=L.length ∧ D.processed≤D.known ∧ L.drop D.processed=active F.state.queue ∧
    L.Nodup ∧ L.toFinset=F.state.processed∪oldActive F.state ∧
    (∀ e∈D.parentPairs,e.1<D.known∧e.2<D.known) ∧
    forestPlantedMapPairs L d D.parentPairs=forestPlantedHistoryParentPairs G T h := by
  induction hh with
  | nil =>
    simp [forestPlantedHistoryBirths,forestPlantedHistoryFrame,forestPlantedOrdinalDecode,
      ForestPlantedOrdinalFrame.empty,canonicalHistory,hStart,hEmpty,oldActive,
      forestPlantedMapPairs,forestPlantedHistoryParentPairs,
      show K.Nodup from hStart ▸ hI.1]
  | @step h hh ih =>
    let F := canonicalHistory G T h
    let a := forestPlantedEagerAnswer G F S
    let F' := canonicalAdvance G F a
    let L := forestPlantedHistoryBirths K h
    let L' := forestPlantedHistoryBirths K (a::h)
    let D := forestPlantedHistoryFrame K.length W h
    let D' := forestPlantedHistoryFrame K.length W (a::h)
    have hLS : L'=L++forestPlantedAnswerBirths a := forest_planted_history_births_snoc K h a
    have hDS : D'=D.step ((forestPlantedArrivalCount W a).map Fin.val) :=
      forest_planted_history_frame_snoc K.length W h a
    obtain ⟨hLen,hProc,hQueue,hNo,hSites,hEdges,hDecode⟩ := ih
    change D.known=L.length at hLen
    change D.processed≤D.known at hProc
    change L.drop D.processed=active F.state.queue at hQueue
    change L.Nodup at hNo
    change L.toFinset=F.state.processed∪oldActive F.state at hSites
    change ∀ e∈D.parentPairs,e.1<D.known∧e.2<D.known at hEdges
    change forestPlantedMapPairs L d D.parentPairs=forestPlantedHistoryParentPairs G T h at hDecode
    change D'.known=L'.length ∧ D'.processed≤D'.known ∧ L'.drop D'.processed=active F'.state.queue ∧
      L'.Nodup ∧ L'.toFinset=F'.state.processed∪oldActive F'.state ∧
      (∀ e∈D'.parentPairs,e.1<D'.known∧e.2<D'.known) ∧
      forestPlantedMapPairs L' d D'.parentPairs=forestPlantedHistoryParentPairs G T (a::h)
    cases hAct : F.state.queue.current with
    | nil =>
      have ha : a=none := by simp [a,forestPlantedEagerAnswer,hAct]
      have hF : F'=F := by simp [F',canonicalAdvance,ha,hAct]
      have hLi : L'=L := by simp [hLS,ha,forestPlantedAnswerBirths]
      have hDi : D'=D := by simp [hDS,ha,forestPlantedArrivalCount,ForestPlantedOrdinalFrame.step]
      rw [hF,hLi,hDi]
      refine ⟨hLen,hProc,hQueue,hNo,hSites,hEdges,?_⟩
      rw [hDecode]
      simp [forestPlantedHistoryParentPairs,ha,F,hAct]
    | cons x old =>
      let B := children G x F.state.unseen S
      have ha : a=some (.inl B) := by simp [a,forestPlantedEagerAnswer,hAct,B,children]
      obtain ⟨hQuota,ys,hRun,_,_⟩ := forest_planted_eager_history_legal G T S hQ hh
      change F.quota=(S∩F.state.unseen).card at hQuota
      have hInv := hRun.invariant G S hI
      change liveInvariant G S F.state at hInv
      have hSub : B⊆hostHits G x F.state.unseen := inter_subset_right
      have hBU : B⊆F.state.unseen := hSub.trans (filter_subset _ _)
      have hValid : B⊆hostHits G x F.state.unseen ∧ B.card≤F.quota ∧
          F.quota-B.card≤(F.state.unseen\hostHits G x F.state.unseen).card := by
        refine ⟨hSub,?_,?_⟩
        · rw [hQuota]
          exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
        · rw [hQuota,show B.card=(S∩hostHits G x F.state.unseen).card from rfl,
            ←intersection_quota_batch S F.state.unseen (hostHits G x F.state.unseen) (filter_subset _ _)]
          exact card_le_card inter_subset_right
      have hState : F'.state=actualPop G F.state x B.toList := by
        simp only [F',ha,canonicalAdvance,hAct,dite_eq_left hValid]
      have hB : B.card≤W+2 := (card_le_card (hSub.trans (filter_subset_filter _ (subset_univ _)))).trans (hCap x)
      have hLi : L'=L++B.toList := by simp [hLS,ha,forestPlantedAnswerBirths]
      have hDi : D'=D.step (some B.card) := by
        simp [hDS,ha,forestPlantedArrivalCount,offspringCountWindow,min_eq_right hB]
      have hHead : L.drop D.processed=x::(old++F.state.queue.next) := by
        simpa only [active,hAct,List.cons_append] using hQueue
      obtain ⟨hi,hx⟩ := forest_planted_label_at_queue_head L d x D.processed _ hHead
      have hLen' : D'.known=L'.length := by simp [hDi,ForestPlantedOrdinalFrame.step,hLi,hLen]
      have hp' : D'.processed≤D'.known := by
        rw [hDi]
        change D.processed+1≤D.known+B.card
        omega
      have hAct' : active F'.state.queue=(active F.state.queue).tail++B.toList := by
        rw [hState]
        exact fifo_exact_pop _ _ (by simp [hAct])
      have hQueue' : L'.drop D'.processed=active F'.state.queue := by
        rw [hLi,hDi,hAct']
        change (L++B.toList).drop (D.processed+1)=(active F.state.queue).tail++B.toList
        rw [List.drop_append,List.drop_add_one_eq_tail_drop,hQueue]
        have he : D.processed+1-L.length=0 := by omega
        rw [he,List.drop_zero]
      have hNo' : L'.Nodup := by
        rw [hLi]
        apply List.nodup_append.mpr
        refine ⟨hNo,B.nodup_toList,?_⟩
        intro y hyL b hyB heq
        subst b
        have hL : y∈F.state.processed∪oldActive F.state := by rw [←hSites]; exact List.mem_toFinset.mpr hyL
        have hU := hBU (mem_toList.mp hyB)
        rcases mem_union.mp hL with hp|ha
        · exact disjoint_left.mp hInv.2.2.2.2.1 hp hU
        · exact disjoint_left.mp hInv.2.2.1 ha hU
      have hSites' : L'.toFinset=F'.state.processed∪oldActive F'.state := by
        rw [hLi,List.toFinset_append,toList_toFinset,hSites]
        have hP' : F'.state.processed=insert x F.state.processed := by rw [hState]; rfl
        change (F.state.processed∪(active F.state.queue).toFinset)∪B=
          F'.state.processed∪(active F'.state.queue).toFinset
        rw [hP',hAct']
        simp only [hAct,active,List.cons_append,List.tail_cons,
          List.toFinset_append,List.toFinset_cons,toList_toFinset]
        ext y
        simp only [mem_union,mem_insert]
        tauto
      have hEdges' (e : ℕ×ℕ) (he : e∈D'.parentPairs) : e.1<D'.known∧e.2<D'.known := by
        rw [hDi] at he ⊢
        dsimp [ForestPlantedOrdinalFrame.step] at he ⊢
        rcases mem_union.mp he with he|he
        · obtain ⟨h1,h2⟩:=hEdges e he
          omega
        · obtain ⟨j,hj,rfl⟩:=mem_image.mp he
          have hJ := mem_range.mp hj
          dsimp
          omega
      refine ⟨hLen',hp',hQueue',hNo',hSites',hEdges',?_⟩
      have hBRow := forest_planted_ordinal_parent_row L B.toList d x D.processed hi hx
      simp only [length_toList,toList_toFinset] at hBRow
      have hBound : ∀ e∈D.parentPairs,e.1<L.length∧e.2<L.length := by simpa only [hLen] using hEdges
      rw [hLi,hDi]
      change forestPlantedMapPairs (L++B.toList) d
          (D.parentPairs∪(range B.card).image (fun j=>(D.processed,D.known+j)))=_
      have hUnion : ∀ E E',forestPlantedMapPairs (L++B.toList) d (E∪E')=
          forestPlantedMapPairs (L++B.toList) d E∪forestPlantedMapPairs (L++B.toList) d E' :=
        fun _ _=>image_union _ _
      rw [hUnion,forest_planted_ordinal_extend_old L B.toList d D.parentPairs hBound,hDecode,hLen,hBRow]
      simp [forestPlantedHistoryParentPairs,ha,F,hAct]

#print axioms forest_planted_ordinal_eager_history
end
end JSP960.CriticalQuery.FixedSample
