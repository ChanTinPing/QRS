module

public import CriticalQueryTrueResidualForestNativeCorePlantedEager
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedParentSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V→ℝ) (T : CanonicalCursor V) (S : Finset V) : ℕ→ℝ
  | 0 => 0
  | n+1 =>
    match T.state.queue.current with
    | [] => 0
    | x::_ => f x + forestPlantedParentSum G f
        (canonicalAdvance G T (forestPlantedEagerAnswer G T S)) S n

omit [Fintype V] in
theorem forest_planted_eager_legal_run (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) (hT : liveInvariant G S T.state)
    (hQ : T.quota=(S∩T.state.unseen).card) (f : V→ℝ) (n : ℕ) :
    let a := finalHistory n [] (forestPlantedEagerTape G T S n)
    let F := (canonicalHistory G T a).state
    (∃ ys : List (Observation V), TrueBFSRun G S T.state ys F ∧ (∀ x,.restart x∉ys) ∧ ys.length≤n) ∧
    T.state.processed⊆F.processed ∧
    forestPlantedParentSum G f T S n = ∑ x∈F.processed\T.state.processed,f x := by
  induction n generalizing T with
  | zero =>
    dsimp only [finalHistory,canonicalHistory,forestPlantedParentSum]
    exact ⟨⟨[],.nil _,by simp,by simp⟩,Subset.rfl,by simp⟩
  | succ n ih =>
    let a := forestPlantedEagerAnswer G T S
    let T' := canonicalAdvance G T a
    have hFinal :
        (canonicalHistory G T (finalHistory (n+1) [] (forestPlantedEagerTape G T S (n+1)))).state =
        (canonicalHistory G T' (finalHistory n [] (forestPlantedEagerTape G T' S n))).state := by
      change (canonicalHistory G T (finalHistory n [a] (forestPlantedEagerTape G T' S n))).state = _
      rw [show [a]=[]++[a] from rfl,finalHistory_append_old,canonicalHistory_append_seed]
    dsimp only
    rw [hFinal]
    cases h : T.state.queue.current with
    | nil =>
      have ha : a=none := by simp [a,forestPlantedEagerAnswer,h]
      have hT' : T'=T := by simp [T',canonicalAdvance,ha,h]
      change _ ∧ _ ∧ forestPlantedParentSum G f T S (n+1)=_
      rw [hT']
      have H := ih T hT hQ
      have hZero : forestPlantedParentSum G f T S n=0 := by cases n <;> simp [forestPlantedParentSum,h]
      have hZero' : forestPlantedParentSum G f T S (n+1)=0 := by simp [forestPlantedParentSum,h]
      obtain ⟨⟨ys,hys,h0,hL⟩,hSub,hf⟩ := H
      exact ⟨⟨ys,hys,h0,hL.trans (Nat.le_succ _)⟩,hSub,hZero'.trans (hZero.symm.trans hf)⟩
    | cons x old =>
      have ha : a=some (.inl (children G x T.state.unseen S)) := by simp [a,forestPlantedEagerAnswer,h,children]
      obtain ⟨_,hStep,hQ'⟩ := canonical_observed_pop G S T hQ x old h
      rw [←ha] at hStep hQ'
      obtain ⟨⟨ys,hys,h0,hLen⟩,hSub,hf⟩ := ih T' (hStep.invariant G S hT) hQ'
      let F := (canonicalHistory G T' (finalHistory n [] (forestPlantedEagerTape G T' S n))).state
      have hNot : x∉T.state.processed := fun hx=>(disjoint_left.mp hT.2.2.2.1
        (by simp [oldActive,active,h])) hx
      have hProcessed : T'.state.processed=insert x T.state.processed := by
        let B := hostHits G x T.state.unseen
        let H := children G x T.state.unseen S
        have hG : H⊆B ∧ H.card≤T.quota ∧ T.quota-H.card≤(T.state.unseen\B).card := by
          refine ⟨inter_subset_right,?_,?_⟩
          · rw [hQ]; exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
          · change T.quota-(S∩B).card≤_
            rw [hQ,←intersection_quota_batch S T.state.unseen B (filter_subset _ _)]
            exact card_le_card inter_subset_right
        have hg : children G x T.state.unseen S⊆hostHits G x T.state.unseen ∧
            (children G x T.state.unseen S).card≤T.quota ∧
            T.quota-(children G x T.state.unseen S).card≤(T.state.unseen\hostHits G x T.state.unseen).card := hG
        simp only [T',canonicalAdvance,ha,h,dif_pos hg,actualPop]
      have hTSub : T.state.processed⊆F.processed := by rw [hProcessed] at hSub; exact subset_insert _ _ |>.trans hSub
      have hX : x∈F.processed := by rw [hProcessed] at hSub; exact hSub (mem_insert_self _ _)
      have hSplit : F.processed\T.state.processed = insert x (F.processed\T'.state.processed) := by
        ext z
        rw [hProcessed]
        simp only [mem_sdiff,mem_insert,not_or]
        by_cases hz : z=x
        · subst z; simp [hNot,hX]
        · simp [hz]
      refine ⟨⟨.batch _ _ :: ys,.cons _ _ _ _ _ hStep hys,?_,by simp; omega⟩,hTSub,?_⟩
      · intro z hZ
        rcases List.mem_cons.mp hZ with hZ|hZ
        · cases hZ
        · exact h0 z hZ
      · change forestPlantedParentSum G f T S (n+1)=_
        unfold forestPlantedParentSum
        rw [h]
        change f x+forestPlantedParentSum G f T' S n=_
        change f x+forestPlantedParentSum G f T' S n=∑ z∈F.processed\T.state.processed,f z
        rw [hf,hSplit,sum_insert]
        have hx : x∈T'.state.processed := by rw [hProcessed]; exact mem_insert_self _ _
        simp [hx]

#print axioms forest_planted_eager_legal_run
end
end JSP960.CriticalQuery.FixedSample
