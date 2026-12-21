module

public import SATReverseNativeQueuePaid
public import SATReversePortSamplerCore
@[expose] public section

/-! An address-preserving overlay on the original queue. Invalid letters
are totalized by a missing path, without altering the raw queue. The
true continuation never draws an invalid entry, including zero rows. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem nativeOnwardSlot_ne {J : Type} (w : AtWordPort J) (i : Fin (onwardsWord w).1) :
    nativeOnwardSlot w i ≠ w.2 := by
  rcases w with ⟨⟨n,w⟩,j⟩
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => exact Fin.succAbove_ne j i

def nativeQueueTurn {J : Type} (job : NativeQueueJob J) (w : AtWordPort J)
    (h : atPortLabel w=job.label) (i : Fin (onwardsWord w).1) :
    WordTurn J job.label ((onwardsWord w).2 i) :=
  ⟨job.side,w.1,w.2,nativeOnwardSlot w i,(nativeOnwardSlot_ne w i).symm,
   h,(nativeOnwardSlot_report w i).symm⟩

structure NativePathJob {J : Type} (start : J) where
  raw : NativeQueueJob J
  path : Option (WordPath J start raw.label)

def nativePathAdd {J : Type} {start : J} (p : NativePathJob start) (w : AtWordPort J)
    (r : ℕ) (i : Fin (onwardsWord w).1) : NativePathJob start :=
  ⟨⟨p.raw.addr++[(nativeOnwardSlot w i).val], r, !p.raw.side, (onwardsWord w).2 i⟩,
    if h : atPortLabel w=p.raw.label then
      p.path.map (fun old => old.snoc (nativeQueueTurn p.raw w h i))
    else none⟩

def nativePathChildren {J : Type} {start : J} (D : ℕ) (p : NativePathJob start)
    (w : AtWordPort J) : List (NativePathJob start) :=
  match p.raw.remaining with
  | 0 => []
  | r+1 => if (onwardsWord w).1>D then [] else
      (List.finRange (onwardsWord w).1).map (nativePathAdd p w r)

theorem nativePathChildren_raw {J : Type} {start : J} (D : ℕ) (p : NativePathJob start)
    (w : AtWordPort J) :
    (nativePathChildren D p w).map NativePathJob.raw = queueNativeChildren D p.raw w := by
  cases h : p.raw.remaining with
  | zero => simp [nativePathChildren,queueNativeChildren,h]
  | succ r =>
    by_cases hd : (onwardsWord w).1>D
    · simp [nativePathChildren,queueNativeChildren,h,hd]
    · simp [nativePathChildren,queueNativeChildren,h,hd,List.map_map,nativePathAdd,Function.comp_def]

def nativePathStep {J : Type} {start : J} (D : ℕ) (q : List (NativePathJob start))
    (w : NativeQueueLetter J) : List (NativePathJob start) :=
  match q,w with
  | [],_ => []
  | _::tail,none => tail
  | p::tail,some word => nativePathChildren D p word++tail

theorem nativePathStep_raw {J : Type} {start : J} (D : ℕ) (q : List (NativePathJob start))
    (w : NativeQueueLetter J) :
    (nativePathStep D q w).map NativePathJob.raw = queueNativeStep D (q.map NativePathJob.raw) w := by
  cases q with
  | nil => rfl
  | cons p tail =>
    cases w with
    | none => rfl
    | some word => simp [nativePathStep,queueNativeStep,nativePathChildren_raw]

def replayNativePathQueue {J : Type} (D : ℕ) (root : NativeQueueJob J) :
    (n : ℕ) → LiveHistory (NativeQueueLetter J) n → List (NativePathJob root.label)
  | 0,_ => [⟨root,some (.nil root.label)⟩]
  | n+1,(h,w) => nativePathStep D (replayNativePathQueue D root n h) w

theorem replayNativePathQueue_raw {J : Type} (D : ℕ) (root : NativeQueueJob J)
    (n : ℕ) (h : LiveHistory (NativeQueueLetter J) n) :
    (replayNativePathQueue D root n h).map NativePathJob.raw = replayNativeQueue D root n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases h with ⟨h,w⟩
    change (nativePathStep D (replayNativePathQueue D root n h) w).map NativePathJob.raw = _
    rw [nativePathStep_raw,ih]
    rfl

theorem nativePathAdd_exact {J : Type} {start : J} (p : NativePathJob start)
    {before : WordPath J start p.raw.label} (hp : p.path=some before)
    (w : AtWordPort J) (hw : atPortLabel w=p.raw.label) (r : ℕ)
    (i : Fin (onwardsWord w).1) :
    (nativePathAdd p w r i).path=some (before.snoc (nativeQueueTurn p.raw w hw i)) := by
  simp [nativePathAdd,hw,hp]

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
theorem markContinuation_retains_entry (ν : Measure (CountedReport J)) (a : J) :
    ∀ᵐ p ∂markContinuation ν a, atPortLabel p=a := by
  rw [ae_iff]
  by_cases ha : (wordSocketLaw ν) {a}=0
  · rw [markContinuation,ite_eq_left ha]
    rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet, Set.indicator_of_notMem]
    simp [atPortLabel,defaultWordPort]
  · rw [markContinuation,ite_eq_right ha,cond_apply]
    · have he : (atPortLabel ⁻¹' ({a} : Set J)) ∩
          {p : AtWordPort J | ¬ atPortLabel p = a}=∅ := by ext p; simp
      rw [he,measure_empty,mul_zero]
    · exact (measurableSet_singleton a).preimage (measurable_of_countable _)

def nativeQueueLegal {J : Type} (q : List (NativeQueueJob J)) (w : NativeQueueLetter J) : Prop :=
  match q,w with
  | [],_ => True
  | _::_,none => True
  | p::_,some word => atPortLabel word=p.label

theorem nativeQueueNextLaw_legal (W : ActualWordSides J) (q : List (NativeQueueJob J)) :
    ∀ᵐ w ∂nativeQueueNextLaw W q, nativeQueueLegal q w := by
  cases q with
  | nil => simp [nativeQueueLegal]
  | cons p q =>
    change ∀ᵐ w ∂(if p.remaining=0 then Measure.dirac (none : NativeQueueLetter J)
      else (markContinuation (W.law p.side) p.label).map some),nativeQueueLegal (p::q) w
    by_cases hp : p.remaining=0
    · rw [ite_eq_left hp,ae_iff]
      rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet, Set.indicator_of_notMem]
      simp [nativeQueueLegal]
    · rw [ite_eq_right hp,ae_map_iff (measurable_of_countable _).aemeasurable]
      · exact markContinuation_retains_entry (W.law p.side) p.label
      · exact (Set.to_countable {w : NativeQueueLetter J | nativeQueueLegal (p::q) w}).measurableSet

omit [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
theorem nativePathStep_exists {start : J} (D : ℕ) (q : List (NativePathJob start))
    (hq : ∀ p∈q,p.path.isSome) (w : NativeQueueLetter J)
    (hw : nativeQueueLegal (q.map NativePathJob.raw) w) :
    ∀ p∈nativePathStep D q w,p.path.isSome := by
  cases q with
  | nil => simp [nativePathStep]
  | cons p q =>
    cases w with
    | none =>
      simpa [nativePathStep] using (fun t ht => hq t (List.mem_cons_of_mem _ ht) :
        ∀ t∈q,t.path.isSome)
    | some word =>
      have hw' : atPortLabel word=p.raw.label := hw
      have hp : p.path.isSome := hq p (List.mem_cons_self)
      intro t ht
      change t∈nativePathChildren D p word++q at ht
      rcases List.mem_append.mp ht with h | h
      · cases hr : p.raw.remaining with
        | zero => simp [nativePathChildren,hr] at h
        | succ r =>
          by_cases hd : (onwardsWord word).1>D
          · simp [nativePathChildren,hr,hd] at h
          · simp only [nativePathChildren,hr,ite_eq_right hd] at h
            obtain ⟨i,_,rfl⟩ := List.mem_map.1 h
            simp [nativePathAdd,hw',hp]
      · exact hq t (List.mem_cons_of_mem _ h)

set_option maxHeartbeats 600000 in
theorem replayNativePathQueue_exists_ae (W : ActualWordSides J) (D : ℕ)
    (root : NativeQueueJob J) (n : ℕ) :
    ∀ᵐ h ∂markedTrace (nativeQueueKernel W D root) n,
      ∀ p∈replayNativePathQueue D root n h,p.path.isSome := by
  induction n with
  | zero => simp [replayNativePathQueue]
  | succ n ih =>
    let κ := nativeQueueKernel W D root
    let good (h : LiveHistory (NativeQueueLetter J) n × NativeQueueLetter J) :=
      ∀ p ∈ nativePathStep D (replayNativePathQueue D root n h.1) h.2, p.path.isSome
    have hgood : MeasurableSet {h | good h} := (Set.to_countable {h | good h}).measurableSet
    change ∀ᵐ h ∂(markedTrace κ n ⊗ₘ κ n), good h
    apply Measure.ae_compProd_of_ae_ae hgood
    filter_upwards [ih] with h hh
    have hw := nativeQueueNextLaw_legal W (replayNativeQueue D root n h)
    change ∀ᵐ w ∂κ n h,nativeQueueLegal (replayNativeQueue D root n h) w at hw
    filter_upwards [hw] with w hw
    rw [← replayNativePathQueue_raw] at hw
    exact nativePathStep_exists D _ hh w hw

#print axioms replayNativePathQueue_raw
#print axioms nativePathAdd_exact
#print axioms replayNativePathQueue_exists_ae
end Response.SATModel.ReverseReport
