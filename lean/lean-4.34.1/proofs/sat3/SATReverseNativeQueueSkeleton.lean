module

public import SATReverseMeasurableKLHistory
public import SATReverseActualWordPaths
public import SATEnergyWordPortContinuation
@[expose] public section

/-! An explicit original counted native-word queue, before the
comparison kernel is specified. The queue stores physical numbered
outgoing occurrences, not just symbol values. A bounded-offspring
version deterministically terminates; an overflow is a leaf stop,
not a changed conditional probability of the sampled word. When the
remaining horizon is zero the native queue makes no further word
draw: the separate terminal read may sample the genuine report. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

structure NativeQueueJob (J : Type) where
  addr : List ℕ
  remaining : ℕ
  side : Bool
  label : J

abbrev NativeQueueLetter (J : Type) := Option (AtWordPort J)

instance nativeQueueLetterSpace (J : Type) : MeasurableSpace (NativeQueueLetter J) := ⊤

instance nativeQueueLetterSingleton (J : Type) : MeasurableSingletonClass (NativeQueueLetter J) :=
  ⟨fun _ => trivial⟩

def nativeOnwardSlot {J : Type} : (w : AtWordPort J)→Fin (onwardsWord w).1→Fin w.1.1
  | ⟨⟨0,_⟩,i⟩,_ => Fin.elim0 i
  | ⟨⟨_n+1,_⟩,i⟩,j => i.succAbove j

theorem nativeOnwardSlot_report {J : Type} (w : AtWordPort J) (i : Fin (onwardsWord w).1) :
    (onwardsWord w).2 i=w.1.2 (nativeOnwardSlot w i) := by
  rcases w with ⟨⟨n,w⟩,j⟩
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => rfl

def queueNativeChildren {J : Type} (D : ℕ) (job : NativeQueueJob J)
    (word : AtWordPort J) : List (NativeQueueJob J) :=
  match job.remaining with
  | 0 => []
  | r+1 =>
    let out := onwardsWord word
    if out.1>D then [] else
      (List.finRange out.1).map (fun i =>
        { addr := job.addr++[(nativeOnwardSlot word i).val]
          remaining := r
          side := !job.side
          label := out.2 i })

def queueNativeStep {J : Type} (D : ℕ) (queue : List (NativeQueueJob J))
    (letter : NativeQueueLetter J) : List (NativeQueueJob J) :=
  match queue,letter with
  | [],_ => []
  | _::tail,none => tail
  | job::tail,some word => queueNativeChildren D job word++tail

def replayNativeQueue {J : Type} (D : ℕ) (root : NativeQueueJob J) :
    (n : ℕ) → LiveHistory (NativeQueueLetter J) n → List (NativeQueueJob J)
  | 0,_ => [root]
  | n+1,(earlier,x) => queueNativeStep D (replayNativeQueue D root n earlier) x

variable {J : Type} [mJ : MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

instance nativeQueueHistory_countable (n : ℕ) : Countable (LiveHistory (NativeQueueLetter J) n) := by
  induction n with
  | zero => exact inferInstanceAs (Countable Unit)
  | succ n ih => exact inferInstanceAs (Countable (LiveHistory (NativeQueueLetter J) n×NativeQueueLetter J))

instance nativeQueueHistory_singletons (n : ℕ) :
    MeasurableSingletonClass (LiveHistory (NativeQueueLetter J) n) := by
  induction n with
  | zero => exact inferInstanceAs (MeasurableSingletonClass Unit)
  | succ n ih => exact inferInstanceAs
      (MeasurableSingletonClass (LiveHistory (NativeQueueLetter J) n×NativeQueueLetter J))

def nativeQueueNextLaw (W : ActualWordSides J) (q : List (NativeQueueJob J)) :
    Measure (NativeQueueLetter J) :=
  match q with
  | [] => Measure.dirac none
  | job::_ => if job.remaining=0 then Measure.dirac none
    else (markContinuation (W.law job.side) job.label).map some

theorem nativeQueueNextLaw_probability (W : ActualWordSides J) (q : List (NativeQueueJob J)) :
    IsProbabilityMeasure (nativeQueueNextLaw W q) := by
  cases q with
  | nil => change IsProbabilityMeasure (Measure.dirac none); infer_instance
  | cons j q =>
    change IsProbabilityMeasure (if j.remaining=0 then Measure.dirac (none : NativeQueueLetter J)
      else (markContinuation (W.law j.side) j.label).map some)
    by_cases hj : j.remaining=0
    · rw [ite_eq_left hj]
      infer_instance
    · rw [ite_eq_right hj]
      let _ : IsFiniteMeasure (wordSocketLaw (W.law j.side)) := (W.same j.side).symm ▸ W.finitePorts
      let _ : IsProbabilityMeasure (markContinuation (W.law j.side) j.label) :=
        markContinuation_probability (W.law j.side) j.label
      have hm : Measurable (some : AtWordPort J→NativeQueueLetter J) := measurable_of_countable _
      exact (Measure.isProbabilityMeasure_map_iff (μ:=markContinuation (W.law j.side) j.label)
        hm.aemeasurable).2 inferInstance

def nativeQueueKernel (W : ActualWordSides J) (D : ℕ) (root : NativeQueueJob J) (n : ℕ) :
    Kernel (LiveHistory (NativeQueueLetter J) n) (NativeQueueLetter J) :=
  ⟨fun trace=>nativeQueueNextLaw W (replayNativeQueue D root n trace),measurable_of_countable _⟩

instance nativeQueueKernel_markov (W : ActualWordSides J) (D : ℕ) (root : NativeQueueJob J) (n : ℕ) :
    IsMarkovKernel (nativeQueueKernel W D root n) :=
  ⟨fun h=>nativeQueueNextLaw_probability W (replayNativeQueue D root n h)⟩

def nativeQueueBudget (D : ℕ) : ℕ→ℕ
  | 0 => 1
  | n+1 => 1+D*nativeQueueBudget D n

def nativeQueueWork {J : Type} (D : ℕ) (q : List (NativeQueueJob J)) : ℕ :=
  (q.map (fun j=>nativeQueueBudget D j.remaining)).sum

theorem nativeQueueBudget_positive (D n : ℕ) : 0<nativeQueueBudget D n := by
  cases n <;> simp [nativeQueueBudget]

theorem nativeQueueWork_empty_iff {J : Type} (D : ℕ) (q : List (NativeQueueJob J)) :
    nativeQueueWork D q=0 ↔ q=[] := by
  cases q with
  | nil => simp [nativeQueueWork]
  | cons a q =>
    have h := nativeQueueBudget_positive D a.remaining
    simp only [nativeQueueWork,List.map_cons,List.sum_cons,List.cons_ne_nil,iff_false]
    omega

theorem nativeQueueChildren_work {J : Type} (D : ℕ) (q : NativeQueueJob J) (word : AtWordPort J) :
    nativeQueueWork D (queueNativeChildren D q word)+1≤nativeQueueBudget D q.remaining := by
  by_cases h : q.remaining=0
  · simp [queueNativeChildren,h,nativeQueueWork,nativeQueueBudget]
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero h
  simp only [queueNativeChildren,hr,nativeQueueBudget]
  by_cases hD : (onwardsWord word).1>D
  · simp [hD,nativeQueueWork]
  · simp [hD,nativeQueueWork,List.map_map,Function.comp_def]
    have hs := Nat.mul_le_mul_right (nativeQueueBudget D r) (Nat.le_of_not_gt hD)
    omega

theorem nativeQueueStep_work_lt {J : Type} (D : ℕ) (q : NativeQueueJob J)
    (t : List (NativeQueueJob J)) (x : NativeQueueLetter J) :
    nativeQueueWork D (queueNativeStep D (q::t) x)<nativeQueueWork D (q::t) := by
  have hp := nativeQueueBudget_positive D q.remaining
  cases x with
  | none =>
    simp only [queueNativeStep,nativeQueueWork,List.map_cons,List.sum_cons]
    omega
  | some w =>
    have hp := nativeQueueChildren_work D q w
    simp only [queueNativeStep,nativeQueueWork,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    omega

theorem nativeQueueWork_replay_bound {J : Type} (D : ℕ) (root : NativeQueueJob J)
    (n : ℕ) (w : LiveHistory (NativeQueueLetter J) n) :
    nativeQueueWork D (replayNativeQueue D root n w) ≤ nativeQueueBudget D root.remaining-n := by
  induction n with
  | zero => simp [replayNativeQueue,nativeQueueWork]
  | succ n ih =>
    rcases w with ⟨v,x⟩
    specialize ih v
    change nativeQueueWork D (queueNativeStep D (replayNativeQueue D root n v) x) ≤ _
    cases hq : replayNativeQueue D root n v with
    | nil => simp [queueNativeStep,nativeQueueWork]
    | cons q t =>
      rw [hq] at ih
      have hc := nativeQueueStep_work_lt D q t x
      omega

theorem cappedNativeQueue_exhausted {J : Type} (D : ℕ) (root : NativeQueueJob J)
    (w : LiveHistory (NativeQueueLetter J) (nativeQueueBudget D root.remaining)) :
    replayNativeQueue D root (nativeQueueBudget D root.remaining) w=[] := by
  apply (nativeQueueWork_empty_iff D _).mp
  have h := nativeQueueWork_replay_bound D root _ w
  omega

#print axioms nativeOnwardSlot_report
#print axioms nativeQueueNextLaw_probability
#print axioms nativeQueueKernel_markov
#print axioms cappedNativeQueue_exhausted
end Response.SATModel.ReverseReport

