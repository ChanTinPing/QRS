module

public import CriticalQueryTrueResidualForestNativeCorePlantedSurplusBudget
public import CriticalQueryTrueResidualForestNativeCorePlantedCanvasExact
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def forestPlantedHistoryNoSurplus (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) : List (Arrival (V:=V))→Prop
  | []=>True
  | a::h=>forestPlantedHistoryNoSurplus G T h ∧
      ¬forestPlantedSurplusAnswer G (canonicalHistory G T h) a

omit [Fintype V] in
theorem forest_planted_no_surplus_history_of_tape
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (n : ℕ)
    (h : List (Arrival (V:=V))) (w : Path (Arrival (V:=V)) n)
    (hH : forestPlantedHistoryNoSurplus G T h)
    (hW : ¬anyError (fun hs=>forestPlantedSurplusAnswer G (canonicalHistory G T hs)) n h w) :
    forestPlantedHistoryNoSurplus G T (finalHistory n h w) := by
  induction n generalizing h with
  | zero => exact hH
  | succ n ih =>
    have he := not_or.mp hW
    exact ih (w.1::h) w.2 ⟨hH,he.1⟩ he.2

set_option maxHeartbeats 1700000 in
omit [Fintype V] in
theorem forest_planted_no_surplus_history_induced
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (T : CanonicalCursor V) (S : Finset V)
    (hI : liveInvariant G S T.state) (hQ : T.quota=(S∩T.state.unseen).card)
    {h : List (Arrival (V:=V))} (hHist : ForestPlantedEagerHistory G T S h)
    (hNo : forestPlantedHistoryNoSurplus G T h) :
    let F := canonicalHistory G T h
    literalInducedPairs G (F.state.processed∪oldActive F.state)=
      literalInducedPairs G (T.state.processed∪oldActive T.state)∪
        symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h) := by
  induction hHist with
  | nil => simp [canonicalHistory,forestPlantedHistoryParentPairs,symmetrizeOrderedPairs]
  | @step h hh ih =>
    let F := canonicalHistory G T h
    let a := forestPlantedEagerAnswer G F S
    let F' := canonicalAdvance G F a
    change literalInducedPairs G (F'.state.processed∪oldActive F'.state)=_
    change forestPlantedHistoryNoSurplus G T h∧¬forestPlantedSurplusAnswer G F a at hNo
    cases hc : F.state.queue.current with
    | nil =>
      have ha : a=none := by simp [a,forestPlantedEagerAnswer,hc]
      have hF : F'=F := by simp [F',canonicalAdvance,ha,hc]
      rw [hF]
      simpa [F,forestPlantedHistoryParentPairs,ha,hc] using ih hNo.1
    | cons x old =>
      let B := children G x F.state.unseen S
      have ha : a=some (.inl B) := by simp [a,forestPlantedEagerAnswer,hc,B,children]
      obtain ⟨hQuota,ys,hRun,_,_⟩ := forest_planted_eager_history_legal G T S hQ hh
      change F.quota=(S∩F.state.unseen).card at hQuota
      have hInv := hRun.invariant G S hI
      change liveInvariant G S F.state at hInv
      have hValid : B⊆hostHits G x F.state.unseen ∧ B.card≤F.quota ∧
          F.quota-B.card≤(F.state.unseen\hostHits G x F.state.unseen).card := by
        refine ⟨inter_subset_right,?_,?_⟩
        · rw [hQuota]
          exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
        · rw [hQuota,show B.card=(S∩hostHits G x F.state.unseen).card from rfl,
            ←intersection_quota_batch S F.state.unseen (hostHits G x F.state.unseen) (filter_subset _ _)]
          exact card_le_card inter_subset_right
      have hPop : F'.state=actualPop G F.state x B.toList := by
        simp only [F',ha,canonicalAdvance,hc,dite_eq_left hValid]
      have hAct : active F'.state.queue=(active F.state.queue).tail++B.toList := by
        rw [hPop]
        exact fifo_exact_pop _ _ (by simp [hc])
      have hPart : F'.state.processed∪oldActive F'.state=
          (F.state.processed∪oldActive F.state)∪B := by
        have hPro : F'.state.processed=insert x F.state.processed := by rw [hPop]; rfl
        unfold oldActive
        rw [hPro,hAct]
        simp only [hc,active,List.cons_append,List.tail_cons,
          List.toFinset_append,List.toFinset_cons,toList_toFinset]
        ext y
        simp only [mem_union,mem_insert]
        tauto
      have hNew := forest_planted_surplus_batch_exact G hTF S F hInv x old hc (ha ▸ hNo.2)
      rw [hPart,hNew,ih hNo.1]
      have hPa : forestPlantedHistoryParentPairs G T (a::h)=
          forestPlantedHistoryParentPairs G T h∪forestPlantedPhysicalParentRow x B := by
        simp only [forestPlantedHistoryParentPairs,ha,show (canonicalHistory G T h).state.queue.current=x::old from hc]
      rw [hPa]
      simp only [symmetrizeOrderedPairs,image_union]
      ac_rfl

set_option maxHeartbeats 1300000 in
theorem forest_planted_closed_no_extra_of_no_surplus
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (K S : Finset V) (hKS : K⊆S) (k : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hQ : k=(S∩((univ:Finset V)\K)).card)
    {h : List (Arrival (V:=V))}
    (hHist : ForestPlantedEagerHistory G (forestPlantedCursor K k hk) S h)
    (hNo : forestPlantedHistoryNoSurplus G (forestPlantedCursor K k hk) h)
    (hClosed : active (canonicalHistory G (forestPlantedCursor K k hk) h).state.queue=[]) :
    let T := forestPlantedCursor K k hk
    literalInducedPairs G (canonicalHistory G T h).state.processed=
      literalInducedPairs G K∪symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h) := by
  intro T
  have hI : liveInvariant G S T.state :=
    forest_planted_fifo_start G univ S K.toList K.nodup_toList (by simpa using hKS) (subset_univ _)
  have hQ' : T.quota=(S∩T.state.unseen).card := by
    simpa [T,forestPlantedCursor,forestPlantedFIFOState] using hQ
  have he := forest_planted_no_surplus_history_induced G hTF T S hI hQ' hHist hNo
  change active (canonicalHistory G T h).state.queue=[] at hClosed
  dsimp only at he
  simp only [oldActive,hClosed,List.toFinset_nil,union_empty] at he
  simpa [T,forestPlantedCursor,forestPlantedFIFOState,active] using he

#print axioms forest_planted_closed_no_extra_of_no_surplus
end
end JSP960.CriticalQuery.FixedSample
