module

public import CriticalQueryTrueResidualForestNativeCoreJanossyVeto
public import CriticalQueryTrueResidualForestNativeCorePlantedNoOtherCycle
public import CriticalQueryTrueResidualForestNativeCorePlantedParentSum
@[expose] public section

/-! The exact seed/tape atom is a measurable canonical eager atom,
including absorption after the seeded queue empties. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPlantedTapeEnd (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (w : Path (Arrival (V:=V)) n) : CanonicalCursor V :=
  canonicalHistory G T (finalHistory n [] w)

omit [Fintype V] in
theorem forest_planted_tape_end_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (a : Arrival (V:=V)) (w : Path (Arrival (V:=V)) n) :
    forestPlantedTapeEnd G T (n+1) (a,w)=forestPlantedTapeEnd G (canonicalAdvance G T a) n w := by
  unfold forestPlantedTapeEnd
  change canonicalHistory G T (finalHistory n [a] w)=_
  rw [show [a]=[]++[a] from rfl,finalHistory_append_old,canonicalHistory_append_seed]

omit [Fintype V] in
theorem forest_planted_tape_end_unseen_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (n : ℕ) (w : Path (Arrival (V:=V)) n) :
    (forestPlantedTapeEnd G T n w).state.unseen⊆T.state.unseen := by
  induction n generalizing T with
  | zero => exact Subset.rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    rw [forest_planted_tape_end_succ]
    exact (ih _ w).trans (canonicalAdvance_unseen_subset G T a)

omit [Fintype V] in
theorem forest_planted_same_inspected_eager_tape (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S X : Finset V) (hQ : T.quota=(S∩T.state.unseen).card)
    (n : ℕ)
    (he : S∩(T.state.unseen\(forestPlantedTapeEnd G T n (forestPlantedEagerTape G T S n)).state.unseen)=
      X∩(T.state.unseen\(forestPlantedTapeEnd G T n (forestPlantedEagerTape G T S n)).state.unseen)) :
    forestPlantedEagerTape G T X n=forestPlantedEagerTape G T S n := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    let a := forestPlantedEagerAnswer G T S
    let T' := canonicalAdvance G T a
    let w := forestPlantedEagerTape G T' S n
    let F := forestPlantedTapeEnd G T' n w
    change S∩(T.state.unseen\(forestPlantedTapeEnd G T (n+1) (a,w)).state.unseen)=
      X∩(T.state.unseen\(forestPlantedTapeEnd G T (n+1) (a,w)).state.unseen) at he
    rw [forest_planted_tape_end_succ] at he
    change S∩(T.state.unseen\F.state.unseen)=X∩(T.state.unseen\F.state.unseen) at he
    have hSub : T'.state.unseen⊆T.state.unseen := canonicalAdvance_unseen_subset G T a
    have hF : F.state.unseen⊆T'.state.unseen := forest_planted_tape_end_unseen_subset G T' n w
    have hE' : S∩(T'.state.unseen\F.state.unseen)=X∩(T'.state.unseen\F.state.unseen) := by
      have hsub : T'.state.unseen\F.state.unseen⊆T.state.unseen\F.state.unseen :=
        fun z hz=>mem_sdiff.mpr ⟨hSub (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
      have hI (A : Finset V) : A∩(T'.state.unseen\F.state.unseen)=
          (A∩(T.state.unseen\F.state.unseen))∩(T'.state.unseen\F.state.unseen) := by
        rw [inter_assoc,inter_eq_right.mpr hsub]
      rw [hI S,hI X,he]
    have hStep : forestPlantedEagerAnswer G T X=a ∧ T'.quota=(S∩T'.state.unseen).card := by
      cases hAct : T.state.queue.current with
      | nil =>
        have ha : a=none := by simp [a,forestPlantedEagerAnswer,hAct]
        have hKeep : T'=T := by simp [T',canonicalAdvance,ha,hAct]
        rw [hKeep]
        exact ⟨by simp [forestPlantedEagerAnswer,hAct,ha],hQ⟩
      | cons x old =>
        let B := hostHits G x T.state.unseen
        have ha : a=some (.inl (S∩B)) := by simp [a,forestPlantedEagerAnswer,hAct,B]
        obtain ⟨_,hRow,hQ'⟩ := canonical_observed_pop G S T hQ x old hAct
        rw [←show a=some (.inl (children G x T.state.unseen S)) from ha] at hRow hQ'
        have hMiss : T'.state.unseen=T.state.unseen\B := by
          have hg : S∩B⊆B ∧ (S∩B).card≤T.quota ∧ T.quota-(S∩B).card≤(T.state.unseen\B).card := by
            refine ⟨inter_subset_right,?_,?_⟩
            · rw [hQ]; exact card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))
            · rw [hQ,←intersection_quota_batch S T.state.unseen B (filter_subset _ _)]
              exact card_le_card inter_subset_right
          change S∩B⊆hostHits G x T.state.unseen ∧ (S∩B).card≤T.quota ∧
            T.quota-(S∩B).card≤(T.state.unseen\hostHits G x T.state.unseen).card at hg
          simp only [T',ha,canonicalAdvance,hAct,dite_eq_left hg,actualPop,B]
        have hB : B⊆T.state.unseen\F.state.unseen := fun z hz=>
          mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun hf=>(mem_sdiff.mp (hMiss ▸ hF hf)).2 hz⟩
        have hI (A : Finset V) : A∩B=(A∩(T.state.unseen\F.state.unseen))∩B := by
          rw [inter_assoc,inter_eq_right.mpr hB]
        have hEq : S∩B=X∩B := by rw [hI S,hI X,he]
        exact ⟨by simp [forestPlantedEagerAnswer,hAct,ha,B,hEq],hQ'⟩
    have hh := ih T' hStep.2 hE'
    change (forestPlantedEagerAnswer G T X,
        forestPlantedEagerTape G (canonicalAdvance G T (forestPlantedEagerAnswer G T X)) X n)=(a,w)
    rw [hStep.1,hh]

omit [Fintype V] in
theorem forest_true_run_processed_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S T ys F) (hInv : liveInvariant G S T)
    (hP : T.processed⊆S) : F.processed⊆S := by
  induction h with
  | nil => exact hP
  | cons T U F o ys ho hr ih =>
    apply ih (ho.invariant G S hInv)
    cases ho with
    | pop x old h born hn hb =>
      change insert x T.processed⊆S
      refine insert_subset_iff.mpr ⟨?_,hP⟩
      apply hInv.2.1
      simp [oldActive,active,h]
    | restart => exact hP

omit [Fintype V] in
theorem forest_planted_closed_processed_exact (G : SimpleGraph V) (T : LiveState V)
    (S : Finset V) (hInv : liveInvariant G S T) (hP : T.processed⊆S) (hClose : active T.queue=[]) :
    T.processed=S\T.unseen := by
  ext x
  constructor
  · intro hx
    exact mem_sdiff.mpr ⟨hP hx,fun he=>disjoint_left.mp hInv.2.2.2.2.1 hx he⟩
  · intro hx
    have hh : x∈T.processed∪T.unseen := by
      simpa only [oldActive,hClose,List.toFinset_nil,union_empty] using hInv.2.2.2.2.2.1
        (mem_sdiff.mp hx).1
    exact (mem_union.mp hh).resolve_right (mem_sdiff.mp hx).2

set_option maxHeartbeats 2000000 in
omit [Fintype V] in
theorem forest_planted_closed_eager_tape_iff_run
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (S X : Finset V)
    (hI : liveInvariant G S T.state) (hI' : liveInvariant G X T.state)
    (hPS : T.state.processed⊆S) (hPX : T.state.processed⊆X)
    (hQ : T.quota=(S∩T.state.unseen).card) (hQ' : T.quota=(X∩T.state.unseen).card)
    (n : ℕ) {F : LiveState V} {ys : List (Observation V)}
    (hF : (forestPlantedTapeEnd G T n (forestPlantedEagerTape G T S n)).state=F)
    (hClose : active F.queue=[]) (hRun : TrueBFSRun G S T.state ys F) :
    forestPlantedEagerTape G T X n=forestPlantedEagerTape G T S n ↔
      TrueBFSRun G X T.state ys F := by
  constructor
  · intro ht
    obtain ⟨⟨zs,hR,_,_⟩,_,_⟩ := forest_planted_eager_legal_run G T X hI' hQ' (fun _=>0) n
    change TrueBFSRun G X T.state zs (forestPlantedTapeEnd G T n (forestPlantedEagerTape G T X n)).state at hR
    rw [ht,hF] at hR
    have hProcS := forest_planted_closed_processed_exact G F S (hRun.invariant G S hI)
      (forest_true_run_processed_subset G S hRun hI hPS) hClose
    have hProcX := forest_planted_closed_processed_exact G F X (hR.invariant G X hI')
      (forest_true_run_processed_subset G X hR hI' hPX) hClose
    have hE (Y : Finset V) : Y∩(T.state.unseen\F.unseen)=(Y\F.unseen)∩T.state.unseen := by
      ext z
      simp only [mem_inter,mem_sdiff]
      tauto
    apply hRun.replay_same_inspected_sites G S X
    rw [hE S,hE X,←hProcS,←hProcX]
  · intro hr
    apply forest_planted_same_inspected_eager_tape G T S X hQ n
    rw [hF,hRun.positives_exact G S,hr.positives_exact G X]

#print axioms forest_planted_closed_eager_tape_iff_run
end
end JSP960.CriticalQuery.FixedSample

