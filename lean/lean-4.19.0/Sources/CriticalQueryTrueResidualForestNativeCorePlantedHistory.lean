module

public import CriticalQueryTrueResidualForestNativeCorePlantedQuota
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

inductive ForestPlantedEagerHistory (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) : List (Arrival (V:=V))→Prop
  | nil : ForestPlantedEagerHistory G T S []
  | step {h : List (Arrival (V:=V))} : ForestPlantedEagerHistory G T S h →
      ForestPlantedEagerHistory G T S (forestPlantedEagerAnswer G (canonicalHistory G T h) S::h)

omit [Fintype V] in
theorem TrueBFSRun.snoc_step (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F H : LiveState V} {ys : List (Observation V)} {y : Observation V}
    (hr : TrueBFSRun G S T ys F) (hy : TrueBFSStep G S F y H) :
    TrueBFSRun G S T (ys++[y]) H := by
  induction hr with
  | nil T => exact .cons _ _ _ _ _ hy (.nil _)
  | cons T U F z ws hz hw ih => exact .cons _ _ _ _ _ hz (ih hy)

omit [Fintype V] in
theorem forest_planted_eager_history_legal (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V)
    (hQ : T.quota=(S∩T.state.unseen).card)
    {h : List (Arrival (V:=V))} (hh : ForestPlantedEagerHistory G T S h) :
    let F := canonicalHistory G T h
    F.quota=(S∩F.state.unseen).card ∧
    ∃ ys : List (Observation V), TrueBFSRun G S T.state ys F.state ∧ (∀ x,.restart x∉ys) ∧ ys.length≤h.length := by
  induction hh with
  | nil => exact ⟨hQ,[],.nil _,by simp,by simp⟩
  | @step h hh ih =>
    let F := canonicalHistory G T h
    let a := forestPlantedEagerAnswer G F S
    obtain ⟨hQuota,ys,hRun,hNo,hLen⟩ := ih
    change F.quota=(S∩F.state.unseen).card at hQuota
    change TrueBFSRun G S T.state ys F.state at hRun
    change (canonicalAdvance G F a).quota=(S∩(canonicalAdvance G F a).state.unseen).card ∧ ∃ ys,
      TrueBFSRun G S T.state ys (canonicalAdvance G F a).state ∧ _ ∧ ys.length≤(a::h).length
    cases hAct : F.state.queue.current with
    | nil =>
      have ha : a=none := by simp [a,forestPlantedEagerAnswer,hAct]
      have hF : canonicalAdvance G F a=F := by simp [canonicalAdvance,ha,hAct]
      rw [hF]
      exact ⟨hQuota,ys,hRun,hNo,by simpa using hLen.trans (Nat.le_succ h.length)⟩
    | cons x old =>
      have ha : a=some (.inl (children G x F.state.unseen S)) := by
        simp [a,forestPlantedEagerAnswer,hAct,children]
      obtain ⟨_,hStep,hQ'⟩ := canonical_observed_pop G S F hQuota x old hAct
      rw [←ha] at hStep hQ'
      refine ⟨hQ',ys++[.batch _ _],hRun.snoc_step G S hStep,?_,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with he|he
        · exact hNo z he
        · cases (List.mem_singleton.mp he)
      · simpa using Nat.succ_le_succ hLen

omit [Fintype V] in
theorem forest_planted_actual_history_cost (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) (cost : List (Arrival (V:=V))→ℝ)
    (f : V→ℝ) (C L : ℝ) (n : ℕ) (h : List (Arrival (V:=V)))
    (hh : ForestPlantedEagerHistory G T S h)
    (hLocal : ∀ a, ForestPlantedEagerHistory G T S a → a.length<h.length+n →
      cost a≤C+L*forestPlantedParentHere (canonicalHistory G T a) f) :
    forestPlantedGoodEager G T S cost f C L n h := by
  induction n generalizing h with
  | zero => trivial
  | succ n ih =>
    let a := forestPlantedEagerAnswer G (canonicalHistory G T h) S
    exact ⟨hLocal h hh (by omega),ih (a::h) (.step hh) (fun x hx hL=>
      hLocal x hx (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hL))⟩

#print axioms forest_planted_eager_history_legal
#print axioms forest_planted_actual_history_cost
end
end JSP960.CriticalQuery.FixedSample
