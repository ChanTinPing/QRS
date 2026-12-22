module

public import CriticalQueryReferenceFIFOBatchTime
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem referenceBatchTime_mono (R : Finset V) (x : Finset V→Bool) :
    Monotone (referenceBatchTime R x) :=
  monotone_nat_of_le_succ (fun i => by change referenceBatchTime R x i ≤ referenceBatchTime R x i + _ + _; omega)

theorem referenceReadyTime_batch (R : Finset V) (x : Finset V→Bool) (i : ℕ) :
    referenceBatchTime R x i≤referenceReadyTime R x i := by
  unfold referenceReadyTime
  omega

theorem referenceReadyTime_mono (R : Finset V) (x : Finset V→Bool) :
    Monotone (referenceReadyTime R x) := by
  apply monotone_nat_of_le_succ
  intro i
  calc
    _ ≤ referenceBatchTime R x (i+1) := by rw [referenceBatchTime]; exact Nat.le_add_right .. 
    _ ≤ _ := referenceReadyTime_batch R x (i+1)

theorem referenceBatchTime_trace_eq (R : Finset V) (x y : Finset V→Bool) (H : ℕ)
    (h : (referenceFullFIFO R).readTrace x H refFIFOStart=(referenceFullFIFO R).readTrace y H refFIFOStart)
    (i : ℕ) (hi : referenceBatchTime R x i≤H) :
    referenceBatchTime R x i=referenceBatchTime R y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hLe := (referenceBatchTime_mono R x (Nat.le_succ i)).trans hi
    have he := ih hLe
    have hrun := (referenceFullFIFO R).trace_agreement_prefix x y H refFIFOStart h
      (referenceBatchTime R x i) hLe
    simp only [referenceBatchTime, ← he, hrun]

theorem referenceReadyTime_trace_eq (R : Finset V) (x y : Finset V→Bool) (H : ℕ)
    (h : (referenceFullFIFO R).readTrace x H refFIFOStart=(referenceFullFIFO R).readTrace y H refFIFOStart)
    (i : ℕ) (hi : referenceReadyTime R x i≤H) :
    referenceReadyTime R x i=referenceReadyTime R y i := by
  have hl := (referenceReadyTime_batch R x i).trans hi
  have he := referenceBatchTime_trace_eq R x y H h i hl
  have hs := (referenceFullFIFO R).trace_agreement_prefix x y H refFIFOStart h
    (referenceBatchTime R x i) hl
  rw [referenceReadyTime,referenceReadyTime,←he,referenceBatchState,referenceBatchState,←he,hs]

theorem reference_fifo_tape_truncate_eq (R : Finset V) (x y : Finset V→Bool) (m n : ℕ) (hm : m≤n)
    (h : (referenceFullFIFO R).readTrace x n refFIFOStart=(referenceFullFIFO R).readTrace y n refFIFOStart) :
    (referenceFullFIFO R).readTrace x m refFIFOStart=(referenceFullFIFO R).readTrace y m refFIFOStart :=
  ((referenceFullFIFO R).trace_fiber_iff y x m refFIFOStart).mpr (fun e b hb =>
    ((referenceFullFIFO R).trace_fiber_iff y x n refFIFOStart).mp h e b
      ((referenceFullFIFO R).readTrace_mem_mono y refFIFOStart hm _ hb))

def referenceReadyTape (R : Finset V) (i : ℕ) (x : Finset V→Bool) : ℕ×List (Finset V×Bool) :=
  (referenceReadyTime R x i,(referenceFullFIFO R).readTrace x (referenceReadyTime R x i) refFIFOStart)

theorem referenceReadyTape_fiber (R : Finset V) (i : ℕ) (x y : Finset V→Bool) :
    referenceReadyTape R i x=referenceReadyTape R i y ↔
      (referenceFullFIFO R).readTrace x (referenceReadyTime R x i) refFIFOStart=
        (referenceFullFIFO R).readTrace y (referenceReadyTime R x i) refFIFOStart := by
  constructor
  · intro h
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    change referenceReadyTime R x i=referenceReadyTime R y i at h₀
    change _=(referenceFullFIFO R).readTrace y (referenceReadyTime R y i) refFIFOStart at h₁
    rwa [←h₀] at h₁
  · intro h
    have h₀ := referenceReadyTime_trace_eq R x y _ h i le_rfl
    exact Prod.ext h₀ (by simpa only [referenceReadyTape,←h₀] using h)

theorem referenceReadyTape_refines (R : Finset V) (a b : ℕ) (hab : a≤b)
    (x y : Finset V→Bool) (h : referenceReadyTape R b x=referenceReadyTape R b y) :
    referenceReadyTape R a x=referenceReadyTape R a y := by
  apply (referenceReadyTape_fiber R a x y).mpr
  exact reference_fifo_tape_truncate_eq R x y _ _ (referenceReadyTime_mono R x hab)
    ((referenceReadyTape_fiber R b x y).mp h)

theorem referenceReadyState_tape_known (R : Finset V) (i : ℕ) (x y : Finset V→Bool)
    (h : referenceReadyTape R i x=referenceReadyTape R i y) :
    referenceReadyState R x i=referenceReadyState R y i := by
  have h₀ := congrArg Prod.fst h
  change referenceReadyTime R x i=referenceReadyTime R y i at h₀
  have h₁ := (referenceReadyTape_fiber R i x y).mp h
  unfold referenceReadyState
  rw [←h₀]
  exact (referenceFullFIFO R).trace_agreement_prefix x y _ refFIFOStart h₁ _ le_rfl

end
end JSP960.CriticalQuery.Reference
