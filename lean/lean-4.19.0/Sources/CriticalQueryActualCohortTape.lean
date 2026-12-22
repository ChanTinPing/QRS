module

public import CriticalQueryActualCohortBook
@[expose] public section

/-!
# The book's ordered cohorts cover one contiguous real tape suffix
The tape has a reset at a root insertion and the actual parent/birth
pair at every pop. The complete generations and current scanned prefix
flatten to the true chronological sequence since the last reset.
-/
namespace JSP960.CriticalQuery.FIFO
variable {V : Type*}
noncomputable section

def componentBatches {Q : Queue V} (C : CohortBook Q) : CohortBatches V :=
  C.history.reverse.flatten++C.scanned

theorem componentBatches_recordPop (Q : Queue V) (C : CohortBook Q)
    (x : V) (old born : List V) (hx : Q.current=x::old) :
    componentBatches (recordPop Q C x old born hx)=componentBatches C++[(x,born)] := by
  cases Q with
  | mk gen curr next =>
    change curr=x::old at hx
    subst curr
    cases old with
    | nil =>
      change ((C.scanned++[(x,born)])::C.history).reverse.flatten++[] = _
      simp [componentBatches,List.reverse_cons,List.flatten_append,List.append_assoc]
    | cons y rest =>
      change C.history.reverse.flatten++(C.scanned++[(x,born)])=_
      simp [componentBatches,List.append_assoc]

theorem componentBatches_begin (x : V) : componentBatches (beginCohortBook x)=[] := rfl

def trailingPops (initial : CohortBatches V) : List (Option (V×List V))→CohortBatches V :=
  fun tape=>tape.foldl (fun old event=>match event with | none => [] | some b => old++[b]) initial

theorem trailingPops_cons (initial : CohortBatches V) (s : Option (V×List V))
    (tape : List (Option (V×List V))) :
    trailingPops initial (s::tape) =
      trailingPops (match s with | none => [] | some b => initial++[b]) tape := rfl

end
end JSP960.CriticalQuery.FIFO

namespace JSP960.CriticalQuery.FixedSample
open FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

inductive RecordedFIFO (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    LiveState V→List (Observation V)→List (Option (V×List V))→LiveState V→Prop
  | nil (T : LiveState V) : RecordedFIFO G S T [] [] T
  | pop (T F : LiveState V) (x : V) (old : List V) (h : T.queue.current=x::old)
      (born : List V) (hn : born.Nodup) (hb : born.toFinset=children G x T.unseen S)
      (ys : List (Observation V)) (tape : List (Option (V×List V)))
      (rest : RecordedFIFO G S (actualPop G T x born) ys tape F) :
      RecordedFIFO G S T (.batch (hostHits G x T.unseen) born.toFinset::ys) (some (x,born)::tape) F
  | restart (T F : LiveState V) (x : V) (h : active T.queue=[])
      (hx : x∈S∩T.unseen) (hd : x∉T.processed)
      (ys : List (Observation V)) (tape : List (Option (V×List V)))
      (rest : RecordedFIFO G S (actualRestart T x) ys tape F) :
      RecordedFIFO G S T (.restart x::ys) (none::tape) F

theorem TrueBFSRun.recorded_tape (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F) :
    ∃ tape,RecordedFIFO G S T ys tape F := by
  induction h with
  | nil => exact ⟨[],.nil _⟩
  | cons T U F o ys hv ht ih =>
    obtain ⟨tape,hR⟩ := ih
    cases hv with
    | pop x old hx born hn hb =>
      exact ⟨some (x,born)::tape,.pop T _ x old hx born hn hb ys tape hR⟩
    | restart x hE hx hd =>
      exact ⟨none::tape,.restart T _ x hE hx hd ys tape hR⟩

theorem RecordedFIFO.cohorts_follow_real_tape (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {T F : LiveState V} {ys : List (Observation V)}
    {tape : List (Option (V×List V))} (h : RecordedFIFO G S T ys tape F)
    (C : CohortBook T.queue) :
    ∃ C' : CohortBook F.queue,componentBatches C'=trailingPops (componentBatches C) tape := by
  induction h with
  | nil => exact ⟨C,rfl⟩
  | pop T F x old hx born hn hb ys tape rest ih =>
    obtain ⟨C',hEq⟩ := ih (recordPop T.queue C x old born hx)
    refine ⟨C', ?_⟩
    rw [hEq, trailingPops_cons]
    exact congrArg (fun init => trailingPops init tape) (componentBatches_recordPop _ _ _ _ _ hx)
  | restart T F x hE hx hd ys tape rest ih =>
    obtain ⟨C',hEq⟩ := ih (beginCohortBook x)
    refine ⟨C', ?_⟩
    rw [hEq, trailingPops_cons]
    exact congrArg (fun init => trailingPops init tape) (componentBatches_begin x)

theorem actual_fifo_cohorts_are_recorded (G : SimpleGraph V) [DecidableRel G.Adj] (P S : Finset V)
    {F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S (initialState P) ys F) :
    ∃ tape, RecordedFIFO G S (initialState P) ys tape F ∧
      ∃ C : CohortBook F.queue,componentBatches C=trailingPops [] tape := by
  obtain ⟨tape,hTape⟩ := h.recorded_tape G S
  exact ⟨tape,hTape,hTape.cohorts_follow_real_tape G S emptyCohortBook⟩

#print axioms actual_fifo_cohorts_are_recorded
end
end JSP960.CriticalQuery.FixedSample
