module

public import CriticalQueryActualCoarseCaps
public import CriticalQueryActualSignedTally
@[expose] public section

/-!
# Scalar reflection for the genuine fixed-size FIFO
Use the exact unweighted offspring walk. Forced roots add one queue slot
and one regulator unit, only when the queue is empty. This supplies true
finite width/root bounds given the usual centered-score plus drift bill.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

def queueLen (i : ℕ) : ℝ := (active (C.state i).queue).length
def rootCount (i : ℕ) : ℝ := (C.state i).roots.card
def netOffspring (i : ℕ) : ℝ :=
  if i∈C.popIndices then (C.births i).card-1 else 0

theorem actual_scalar_reflection_step (hS : S⊆P) (i : ℕ) (hi : i<K) :
    C.queueLen (i+1)-C.rootCount (i+1)=C.queueLen i-C.rootCount i+C.netOffspring i ∧
    (C.rootCount (i+1)=C.rootCount i ∨ (C.queueLen i=0 ∧ C.rootCount (i+1)=C.rootCount i+1)) := by
  have hStep {T F : LiveState V} {o : Observation V} (h : TrueBFSStep G S T o F)
      (hT : liveInvariant G S T) (hr : FixedSample.pendingRoot T) :
      ((active F.queue).length:ℝ)-(F.roots.card:ℝ)=
        ((active T.queue).length:ℝ)-(T.roots.card:ℝ)+
          (if active T.queue≠[] then ((observationBirth o).card:ℝ)-1 else 0) ∧
      ((F.roots.card:ℝ)=T.roots.card ∨
         ((active T.queue).length=0 ∧ ((F.roots.card:ℝ))=(T.roots.card:ℝ)+1)) := by
    cases h with
    | pop x old hQ born hn hb =>
      have he : active T.queue=x::(old++T.queue.next) := by simp [active,hQ]
      have hEQ : active (actualPop G T x born).queue=(active T.queue).tail++born :=
        fifo_exact_pop T.queue born (by simp [hQ])
      rw [hEQ,he]
      simp only [List.tail_cons,List.length_append,List.length_cons,actualPop,observationBirth,
        List.toFinset_card_of_nodup hn,Nat.cast_add,Nat.cast_one,ite_eq_left (List.cons_ne_nil _ _)]
      exact ⟨by ring,Or.inl True.intro⟩
    | restart x hQ hx hD =>
      have hno : x∉T.roots := by
        intro hxR
        rcases hr x hxR with hrD|hrQ
        · exact hD hrD
        · rw [hQ] at hrQ
          cases hrQ
      have hNew := fifo_exact_restart 0 x
      change ((active (afterRestart 0 x)).length:ℝ)-((insert x T.roots).card:ℝ)=_ ∧ _
      simp only [hNew,hQ,List.length_nil,List.length_cons,Nat.cast_one,Nat.cast_zero,ne_eq,not_true_eq_false,
        ite_false,card_insert_of_notMem hno,Nat.cast_add,actualRestart,add_zero]
      exact ⟨by ring,Or.inr ⟨True.intro,True.intro⟩⟩
  have hh := hStep (C.transitions i hi) (C.invariant hS i hi.le) (C.root_pending i hi.le)
  simpa [queueLen,rootCount,netOffspring,popIndices,hi,births] using hh

theorem actual_scalar_walk_identity (hS : S⊆P) (i : ℕ) (hi : i≤K) :
    C.queueLen i-C.rootCount i=∑ j∈range i,C.netOffspring j := by
  induction i with
  | zero => simp [C.initial,initialState,queueLen,rootCount,active]
  | succ i ih =>
    rw [sum_range_succ,←ih (by omega)]
    exact (C.actual_scalar_reflection_step hS i (by omega)).1

theorem actual_width_and_roots (hS : S⊆P) (A : ℝ) (hA : 0≤A)
    (hM : ∀ i ≤ K,|∑ j∈range i,C.netOffspring j|≤A) (i : ℕ) (hi : i≤K) :
    C.rootCount i≤A+1 ∧ C.queueLen i≤2*A+1 := by
  have hr : C.rootCount i≤A+1 := by
    induction i with
    | zero => simp [C.initial,initialState,rootCount]; linarith
    | succ i ih =>
      rcases (C.actual_scalar_reflection_step hS i (by omega)).2 with h|h
      · rw [h]
        exact ih (by omega)
      · have hsum := C.actual_scalar_walk_identity hS i (by omega)
        have hLower := (abs_le.mp (hM i (by omega))).1
        rw [h.1] at hsum
        linarith [h.2]
  have hw := C.actual_scalar_walk_identity hS i hi
  exact ⟨hr,by linarith [(abs_le.mp (hM i hi)).2]⟩

#print axioms actual_width_and_roots
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
