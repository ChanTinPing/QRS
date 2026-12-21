module

public import CriticalQueryFIFOPrefixPropagation
public import CriticalQueryTrueFIFOTranscript
@[expose] public section

/-!
# A real FIFO state's two cohorts have their ordered batch ancestry
A transcript logs complete generations in reverse order and the exact
parent batches processed in the current generation. At restart there is
only one new base vertex. At promotion the existing batches are carried
literally into the next generation, including empty child batches.
-/
namespace JSP960.CriticalQuery.FIFO
noncomputable section
variable {V : Type*}

abbrev CohortBatches (V : Type*) := List (V×List V)

def cohortFull (seed : List V) : List (CohortBatches V)→List V
  | [] => seed
  | gen::_ => childList gen

def coherentCohorts (seed : List V) : List (CohortBatches V)→Prop
  | [] => True
  | gen::gens => parentList gen=cohortFull seed gens ∧ coherentCohorts seed gens

structure CohortBook (Q : Queue V) where
  seed : List V
  scanned : CohortBatches V
  history : List (CohortBatches V)
  seed_short : seed.length≤1
  depth : history.length=Q.generation
  current_full : parentList scanned++Q.current=cohortFull seed history
  next_full : Q.next=childList scanned
  coherent : coherentCohorts seed history

def emptyCohortBook : CohortBook (⟨0,[],[]⟩ : Queue V) :=
  ⟨[],[],[],by simp,rfl,rfl,rfl,trivial⟩

def beginCohortBook (x : V) : CohortBook (afterRestart 0 x) :=
  ⟨[x],[],[],by simp,rfl,rfl,rfl,trivial⟩

theorem parentList_append (S T : CohortBatches V) :
    parentList (S++T)=parentList S++parentList T := by simp [parentList]

theorem childList_append (S T : CohortBatches V) :
    childList (S++T)=childList S++childList T := by simp [childList]

def recordPop (Q : Queue V) (C : CohortBook Q) (x : V) (old born : List V)
    (hx : Q.current=x::old) : CohortBook (afterPop Q born) := by
  let B := C.scanned++[(x,born)]
  have hB : parentList B++old=cohortFull C.seed C.history := by
    have h := C.current_full
    rw [hx] at h
    simpa [B,parentList_append,parentList,List.append_assoc] using h
  have hC : childList B=Q.next++born := by
    rw [childList_append,← C.next_full]
    simp [childList]
  cases old with
  | nil =>
    have hp : afterPop Q born=⟨Q.generation+1,Q.next++born,[]⟩ := by simp [afterPop,hx]
    rw [hp]
    refine ⟨C.seed,[],B::C.history,C.seed_short,by simp [C.depth],?_,rfl,?_⟩
    · simpa [cohortFull,parentList] using hC.symm
    · exact ⟨by simpa using hB,C.coherent⟩
  | cons v rest =>
    have hp : afterPop Q born=⟨Q.generation,v::rest,Q.next++born⟩ := by simp [afterPop,hx]
    rw [hp]
    exact ⟨C.seed,B,C.history,C.seed_short,C.depth,hB,hC.symm,C.coherent⟩

theorem openCohort_witness {Q : Queue V} (C : CohortBook Q) :
    ∃ more,cohortFull C.seed C.history=parentList C.scanned++more ∧
       Q.current=more ∧ Q.next=childList C.scanned := ⟨Q.current,C.current_full.symm,rfl,C.next_full⟩

theorem promotedCohort_witness {Q : Queue V} (C : CohortBook Q) (h : C.history≠[]) :
    ∃ prev older,C.history=prev::older ∧
      cohortFull C.seed C.history=childList prev ∧
      parentList prev=cohortFull C.seed older := by
  cases hE : C.history with
  | nil => exact (h hE).elim
  | cons prev older =>
    refine ⟨prev,older,rfl,rfl,?_⟩
    have hc := C.coherent
    rw [hE] at hc
    exact hc.1

end
end JSP960.CriticalQuery.FIFO

namespace JSP960.CriticalQuery.FixedSample
open FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem TrueBFSRun.record_cohorts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F)
    (C : Nonempty (CohortBook T.queue)) : Nonempty (CohortBook F.queue) := by
  induction h with
  | nil => exact C
  | cons T U F o os hs ht ih =>
    apply ih
    cases hs with
    | pop x old hx born hn hb => exact ⟨recordPop T.queue C.some x old born hx⟩
    | restart x hE hx hd => exact ⟨beginCohortBook x⟩

theorem actual_fifo_has_cohort_book (G : SimpleGraph V) [DecidableRel G.Adj] (P S : Finset V)
    {F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S (initialState P) ys F) :
    Nonempty (CohortBook F.queue) := h.record_cohorts G S ⟨emptyCohortBook⟩

#print axioms actual_fifo_has_cohort_book
end
end JSP960.CriticalQuery.FixedSample
