module

public import CriticalQueryActualLateReferenceMacroUnread
public import CriticalQueryActualLateReferenceCountPath
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem reference_ordinary_wall_clock_le (R : Finset V) (x : Finset V→Bool) (i : ℕ) :
    referenceActionTime R (fun _=>True) x i ≤ i*(R.card+1) := by
  let g : RefFIFOState V→Prop := fun _=>True
  induction i with
  | zero => simp [referenceActionTime]
  | succ i ih =>
    change referenceActionTime R g x i+referenceActionAdvance R g (referenceActionState R g x i)≤_
    rw [Nat.succ_mul]
    apply Nat.add_le_add ih
    unfold referenceActionAdvance
    split
    · split <;> omega
    · omega

/-- One deterministic microstep horizon is enough to reveal every
state of the finite macro horizon, using only discovery queries. -/
theorem reference_birth_trace_macro_state (R : Finset V) (x y : Finset V→Bool)
    (K : ℕ)
    (h : (referenceBirthOnlyFIFO R R.toList (R.card+1)).readTrace x (K*(R.card+1)) refFIFOStart=
      (referenceBirthOnlyFIFO R R.toList (R.card+1)).readTrace y (K*(R.card+1)) refFIFOStart)
    (i : ℕ) (hi : i≤K) :
    referenceActionTime R (fun _=>True) x i=referenceActionTime R (fun _=>True) y i ∧
      referenceActionState R (fun _=>True) x i=referenceActionState R (fun _=>True) y i := by
  let A := referenceBirthOnlyFIFO R R.toList (R.card+1)
  let g : RefFIFOState V→Prop := fun _=>True
  have hs (m : ℕ) (hm : m≤K*(R.card+1)) : (referenceFullFIFO R).run x m refFIFOStart=
      (referenceFullFIFO R).run y m refFIFOStart := by
    unfold referenceFullFIFO
    rw [←reference_birth_run_eq R R.toList (R.card+1) m x refFIFOStart,
      ←reference_birth_run_eq R R.toList (R.card+1) m y refFIFOStart]
    exact A.trace_agreement_prefix x y _ refFIFOStart h m hm
  have ht (j : ℕ) (hj : j≤K)
      (hn : referenceActionTime R g x j=referenceActionTime R g y j) :
      referenceActionState R g x j=referenceActionState R g y j := by
    unfold referenceActionState
    rw [←hn]
    exact hs _ ((reference_ordinary_wall_clock_le R x j).trans (Nat.mul_le_mul_right _ hj))
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have hI := ih (i.le_succ.trans hi)
    have hn : referenceActionTime R g x (i+1)=referenceActionTime R g y (i+1) := by
      change referenceActionTime R g x i+referenceActionAdvance R g (referenceActionState R g x i)=
        referenceActionTime R g y i+referenceActionAdvance R g (referenceActionState R g y i)
      rw [hI.1,hI.2]
    exact ⟨hn,ht (i+1) hi hn⟩

#print axioms reference_birth_trace_macro_state
end
end JSP960.CriticalQuery.FixedSample

