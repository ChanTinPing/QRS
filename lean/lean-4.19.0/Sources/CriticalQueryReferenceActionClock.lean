module

public import CriticalQueryReferenceVisibleTV
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- True graph-side clock for the common visible actions: a forced root
is a whole action (one microstep); a pop consumes its literal entire
row (r+1 microsteps). A visible stop gate can leave this clock frozen. -/
def referenceActionAdvance (R : Finset V) (gate : RefFIFOState V→Prop) (s : RefFIFOState V) : ℕ := by
  classical
  exact if gate s ∧ s.processed.card<R.card then
    if s.queue=[] then 1 else R.card+1 else 0

def referenceActionTime (R : Finset V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) : ℕ→ℕ
  | 0 => 0
  | i+1 =>
    let k := referenceActionTime R gate x i
    k+referenceActionAdvance R gate ((referenceFullFIFO R).run x k refFIFOStart)

def referenceActionState (R : Finset V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) : RefFIFOState V :=
  (referenceFullFIFO R).run x (referenceActionTime R gate x i) refFIFOStart

theorem referenceActionState_next (R : Finset V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) :
    referenceActionState R gate x (i+1)=
      (referenceFullFIFO R).run x (referenceActionAdvance R gate (referenceActionState R gate x i))
       (referenceActionState R gate x i) := reference_run_add _ _ _ _ _

theorem referenceActionState_freeze (R : Finset V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ)
    (h : ¬(gate (referenceActionState R gate x i) ∧ (referenceActionState R gate x i).processed.card<R.card)) :
    referenceActionState R gate x (i+1)=referenceActionState R gate x i := by
  rw [referenceActionState_next]
  simp [referenceActionAdvance,h,AnchoredExposure.run]

theorem referenceActionState_clean (R : Finset V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) :
    RefFIFOBatchClean R (referenceActionState R gate x i) := by
  induction i with
  | zero => exact refFIFO_batch_clean_zero R
  | succ i ih =>
    let s := referenceActionState R gate x i
    change RefFIFOBatchClean R s at ih
    by_cases hA : gate s ∧ s.processed.card<R.card
    · rw [referenceActionState_next]
      change RefFIFOBatchClean R ((referenceFullFIFO R).run x (referenceActionAdvance R gate s) s)
      cases hQ : s.queue with
      | nil =>
        have h := (refFIFO_prep_queue R x s ih hA.2).1
        unfold referenceActionAdvance
        rw [ite_eq_left hA,ite_eq_left hQ]
        simpa only [referencePreRowTime,hQ,ite_true,referenceFullFIFO] using h
      | cons v Q =>
        have h := (refFIFO_batch_finish_clean R x s ih v Q hQ).1
        rw [referenceActionAdvance,ite_eq_left hA,ite_eq_right (show s.queue ≠ [] by simp [hQ])]
        exact h
    · rw [referenceActionState_freeze R gate x i hA]
      exact ih

theorem referenceActionTime_mono (R : Finset V) (gate : RefFIFOState V→Prop) (x : Finset V→Bool) :
    Monotone (referenceActionTime R gate x) :=
  monotone_nat_of_le_succ (fun i => by rw [referenceActionTime]; exact Nat.le_add_right _ _)

theorem referenceActionTime_trace_eq (R : Finset V) (gate : RefFIFOState V→Prop) (x y : Finset V→Bool)
    (H i : ℕ) (h : (referenceFullFIFO R).readTrace x H refFIFOStart=
      (referenceFullFIFO R).readTrace y H refFIFOStart)
    (hi : referenceActionTime R gate x i≤H) :
    referenceActionTime R gate x i=referenceActionTime R gate y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ht := (referenceActionTime_mono R gate x (Nat.le_succ i)).trans hi
    have he := ih ht
    have hRun := (referenceFullFIFO R).trace_agreement_prefix x y H refFIFOStart h
      (referenceActionTime R gate x i) ht
    rw [referenceActionTime,referenceActionTime]
    dsimp only
    rw [←he,hRun]

def referenceActionTape (R : Finset V) (gate : RefFIFOState V→Prop) (i : ℕ)
    (x : Finset V→Bool) : ℕ×List (Finset V×Bool) :=
  let k := referenceActionTime R gate x i
  (k,(referenceFullFIFO R).readTrace x k refFIFOStart)

theorem referenceActionTape_fiber (R : Finset V) (gate : RefFIFOState V→Prop) (i : ℕ)
    (x y : Finset V→Bool) :
    referenceActionTape R gate i x=referenceActionTape R gate i y ↔
      (referenceFullFIFO R).readTrace x (referenceActionTime R gate x i) refFIFOStart=
        (referenceFullFIFO R).readTrace y (referenceActionTime R gate x i) refFIFOStart := by
  constructor
  · intro h
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    change referenceActionTime R gate x i=referenceActionTime R gate y i at h₀
    change _=(referenceFullFIFO R).readTrace y (referenceActionTime R gate y i) refFIFOStart at h₁
    rwa [←h₀] at h₁
  · intro h
    have h₀ := referenceActionTime_trace_eq R gate x y _ i h le_rfl
    exact Prod.ext h₀ (by simpa only [referenceActionTape,←h₀] using h)

theorem referenceActionState_known (R : Finset V) (gate : RefFIFOState V→Prop) (i : ℕ)
    (x y : Finset V→Bool) (h : referenceActionTape R gate i x=referenceActionTape R gate i y) :
    referenceActionState R gate x i=referenceActionState R gate y i := by
  have h₀ := congrArg Prod.fst h
  change referenceActionTime R gate x i=referenceActionTime R gate y i at h₀
  unfold referenceActionState
  rw [←h₀]
  exact (referenceFullFIFO R).trace_agreement_prefix x y _ refFIFOStart
    ((referenceActionTape_fiber R gate i x y).mp h) _ le_rfl

end
end JSP960.CriticalQuery.Reference
