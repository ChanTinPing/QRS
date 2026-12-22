module

public import CriticalQueryTrueResidualForestNativeCorePlantedHistory
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_planted_eager_history_unfinished_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) (hI : liveInvariant G S T.state)
    (hQ : T.quota=(S∩T.state.unseen).card)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h) :
    let F := canonicalHistory G T h
    F.state.queue.current≠[] →
      F.state.processed.card=T.state.processed.card+h.length := by
  induction hh with
  | nil => simp [canonicalHistory]
  | @step h hh ih =>
    let F := canonicalHistory G T h
    let a := forestPlantedEagerAnswer G F S
    let F' := canonicalAdvance G F a
    change F'.state.queue.current≠[] → F'.state.processed.card=T.state.processed.card+(a::h).length
    intro hNon
    cases hAct : F.state.queue.current with
    | nil =>
      have ha : a=none := by simp [a,forestPlantedEagerAnswer,hAct]
      have hF : F'=F := by simp [F',canonicalAdvance,ha,hAct]
      exact False.elim (hNon (hF ▸ hAct))
    | cons x old =>
      have hCard := ih (by simp [F,hAct])
      obtain ⟨hQuota,ys,hRun,_,_⟩ := forest_planted_eager_history_legal G T S hQ hh
      have hInv := hRun.invariant G S hI
      change liveInvariant G S F.state at hInv
      change F.quota=(S∩F.state.unseen).card at hQuota
      let H := children G x F.state.unseen S
      let B := hostHits G x F.state.unseen
      have ha : a=some (.inl H) := by simp [a,H,forestPlantedEagerAnswer,hAct,children]
      have hg : H⊆B ∧ H.card≤F.quota ∧ F.quota-H.card≤(F.state.unseen\B).card := by
        refine ⟨inter_subset_right,?_,?_⟩
        · rw [hQuota]
          exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
        · rw [hQuota,show H.card=(S∩B).card from rfl,
            ←intersection_quota_batch S F.state.unseen B (filter_subset _ _)]
          exact card_le_card inter_subset_right
      have hX : x∉F.state.processed := by
        exact fun hx=>disjoint_left.mp hInv.2.2.2.1 (by simp [oldActive,active,hAct]) hx
      change F.state.processed.card=T.state.processed.card+h.length at hCard
      change H⊆hostHits G x F.state.unseen ∧ H.card≤F.quota ∧
        F.quota-H.card≤(F.state.unseen\hostHits G x F.state.unseen).card at hg
      simp only [F',canonicalAdvance,hAct,ha,dite_eq_left hg,actualPop,card_insert_of_notMem hX,hCard,List.length_cons]
      omega

theorem forest_planted_small_reach_finishes (G : SimpleGraph V) [DecidableRel G.Adj]
    (K S : Finset V) (hKS : K⊆S) (k : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hQ : k=(S∩((univ:Finset V)\K)).card)
    {h : List (Arrival (V:=V))}
    (hh : ForestPlantedEagerHistory G (forestPlantedCursor K k hk) S h)
    (hCap : (forestPlantedReachSet G S K).card≤h.length) :
    active (canonicalHistory G (forestPlantedCursor K k hk) h).state.queue=[] := by
  let T := forestPlantedCursor K k hk
  let F := canonicalHistory G T h
  have hI : liveInvariant G S T.state := forest_planted_fifo_start G univ S K.toList
    (nodup_toList _) (by simpa using hKS) (subset_univ _)
  have hq : T.quota=(S∩T.state.unseen).card := by simpa [T,forestPlantedCursor,forestPlantedFIFOState] using hQ
  obtain ⟨_,ys,hRun,hNo,_⟩ := forest_planted_eager_history_legal G T S hq hh
  have hInv := hRun.invariant G S hI
  change liveInvariant G S F.state at hInv
  have hR := (forest_seeded_fifo_reachability G univ S K.toList (by simpa using hKS) hRun hNo).1
  change active F.state.queue=[]
  cases he : F.state.queue.current with
  | nil => simp [active,he,hInv.2.2.2.2.2.2.2 he]
  | cons x xs =>
    have hc := forest_planted_eager_history_unfinished_count G T S hI hq hh (by simp [F,he])
    have hx : x∈oldActive F.state := by simp [oldActive,active,he]
    have hnx : x∉F.state.processed := fun h=>disjoint_left.mp hInv.2.2.2.1 hx h
    have hB : insert x F.state.processed⊆forestPlantedReachSet G S K := by
      intro y hy
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      have hp : y∈F.state.processed∪oldActive F.state := by
        rcases mem_insert.mp hy with rfl|hz
        · exact mem_union_right _ hx
        · exact mem_union_left _ hz
      simpa only [toList_toFinset] using hR y hp
    have hC := card_le_card hB
    change F.state.processed.card=T.state.processed.card+h.length at hc
    rw [card_insert_of_notMem hnx,hc] at hC
    exact False.elim (by omega)

#print axioms forest_planted_small_reach_finishes
end
end JSP960.CriticalQuery.FixedSample
