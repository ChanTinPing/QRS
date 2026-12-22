module

public import CriticalQueryActualLateReferencePhysicalCount
public import CriticalQueryReferenceBirthCalendarExact
@[expose] public section
namespace JSP960.CriticalQuery.Reference
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def seededReferenceStart (roots : List V) : RefFIFOState V :=
  ⟨roots.toFinset,roots,none,∅⟩

def seededReferenceFIFO (R : Finset V) :=
  referenceBirthOnlyFIFO R [] (R.card+1)

def seededReferenceAdvance (R : Finset V) (gate : RefFIFOState V→Prop) (s : RefFIFOState V) : ℕ :=
  if gate s ∧ s.queue≠[] then R.card+1 else 0

theorem seededReference_clean_start (R : Finset V) (roots : List V)
    (hRoots : roots.toFinset⊆R) (hND : roots.Nodup) :
    RefFIFOBatchClean R (seededReferenceStart roots) := by
  exact ⟨rfl,hRoots,by simp [seededReferenceStart],hND,by simp [seededReferenceStart]⟩

theorem seededReference_whole_row (R : Finset V) (x : Finset V→Bool)
    (s : RefFIFOState V) (h : RefFIFOBatchClean R s) (v : V) (Q : List V)
    (hQ : s.queue=v::Q) :
    (seededReferenceFIFO R).run x (R.card+1) s=(referenceFullFIFO R).run x (R.card+1) s := by
  have hV : v∈s.found := by rw [h.all,hQ]; simp
  have hS : s=⟨s.found,v::Q,none,s.processed⟩ := by rw [←hQ,←h.scan]
  have hTime : 1+(R.erase v).toList.length+1=R.card+1 := by
    rw [length_toList,card_erase_of_mem (h.found hV)]
    have hp := card_pos.mpr ⟨v,h.found hV⟩
    omega
  have h1 := reference_row_finish_from_queue R [] (R.card+1) (Nat.lt_succ_self _)
    x s.found s.processed Q v h.found hV
  have h2 := reference_row_finish_from_queue R R.toList (R.card+1) (Nat.lt_succ_self _)
    x s.found s.processed Q v h.found hV
  dsimp only at h1 h2
  rw [hTime,←hS] at h1 h2
  unfold seededReferenceFIFO referenceFullFIFO
  rw [reference_birth_run_eq,h1,h2]

def seededReferenceTime (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) : ℕ→ℕ
  | 0 => 0
  | i+1 =>
    let k := seededReferenceTime R roots gate x i
    k+seededReferenceAdvance R gate ((seededReferenceFIFO R).run x k (seededReferenceStart roots))

def seededReferenceState (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) : RefFIFOState V :=
  (seededReferenceFIFO R).run x (seededReferenceTime R roots gate x i) (seededReferenceStart roots)

theorem seededReferenceState_next (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) :
    seededReferenceState R roots gate x (i+1)=
      (seededReferenceFIFO R).run x (seededReferenceAdvance R gate (seededReferenceState R roots gate x i))
       (seededReferenceState R roots gate x i) := reference_run_add _ _ _ _ _

theorem seededReferenceState_clean (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R)
    (hND : roots.Nodup) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ) : RefFIFOBatchClean R (seededReferenceState R roots gate x i) := by
  induction i with
  | zero => exact seededReference_clean_start R roots hRoots hND
  | succ i ih =>
    let s := seededReferenceState R roots gate x i
    change RefFIFOBatchClean R s at ih
    rw [seededReferenceState_next]
    change RefFIFOBatchClean R ((seededReferenceFIFO R).run x (seededReferenceAdvance R gate s) s)
    by_cases hA : gate s ∧ s.queue≠[]
    · rw [seededReferenceAdvance,ite_eq_left hA]
      cases hQ : s.queue with
      | nil => exact (hA.2 hQ).elim
      | cons v Q =>
        rw [seededReference_whole_row R x s ih v Q hQ]
        exact (refFIFO_batch_finish_clean R x s ih v Q hQ).1
    · simpa only [seededReferenceAdvance,ite_eq_right hA,AnchoredExposure.run] using ih

theorem seededReferenceTime_mono (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (x : Finset V→Bool) : Monotone (seededReferenceTime R roots gate x) :=
  monotone_nat_of_le_succ (fun i => by rw [seededReferenceTime]; exact Nat.le_add_right _ _)

theorem seededReferenceTime_trace_eq (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (x y : Finset V→Bool) (H i : ℕ)
    (h : (seededReferenceFIFO R).readTrace x H (seededReferenceStart roots)=
      (seededReferenceFIFO R).readTrace y H (seededReferenceStart roots))
    (hi : seededReferenceTime R roots gate x i≤H) :
    seededReferenceTime R roots gate x i=seededReferenceTime R roots gate y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ht := (seededReferenceTime_mono R roots gate x (Nat.le_succ i)).trans hi
    have he := ih ht
    have hRun := (seededReferenceFIFO R).trace_agreement_prefix x y H (seededReferenceStart roots) h
      (seededReferenceTime R roots gate x i) ht
    simp only [seededReferenceTime,←he,hRun]

def seededReferenceTape (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop) (i : ℕ)
    (x : Finset V→Bool) : ℕ×List (Finset V×Bool) :=
  let k := seededReferenceTime R roots gate x i
  (k,(seededReferenceFIFO R).readTrace x k (seededReferenceStart roots))

theorem seededReferenceTape_fiber (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop) (i : ℕ)
    (x y : Finset V→Bool) :
    seededReferenceTape R roots gate i x=seededReferenceTape R roots gate i y ↔
      (seededReferenceFIFO R).readTrace x (seededReferenceTime R roots gate x i) (seededReferenceStart roots)=
        (seededReferenceFIFO R).readTrace y (seededReferenceTime R roots gate x i) (seededReferenceStart roots) := by
  constructor
  · intro h
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    change seededReferenceTime R roots gate x i=seededReferenceTime R roots gate y i at h₀
    change _=(seededReferenceFIFO R).readTrace y (seededReferenceTime R roots gate y i) (seededReferenceStart roots) at h₁
    rwa [←h₀] at h₁
  · intro h
    have h₀ := seededReferenceTime_trace_eq R roots gate x y _ i h le_rfl
    exact Prod.ext h₀ (by simpa only [seededReferenceTape,←h₀] using h)

theorem seededReferenceState_known (R : Finset V) (roots : List V) (gate : RefFIFOState V→Prop)
    (i : ℕ) (x y : Finset V→Bool) (h : seededReferenceTape R roots gate i x=seededReferenceTape R roots gate i y) :
    seededReferenceState R roots gate x i=seededReferenceState R roots gate y i := by
  have h₀ := congrArg Prod.fst h
  change seededReferenceTime R roots gate x i=seededReferenceTime R roots gate y i at h₀
  unfold seededReferenceState
  rw [←h₀]
  exact (seededReferenceFIFO R).trace_agreement_prefix x y _ (seededReferenceStart roots)
    ((seededReferenceTape_fiber R roots gate i x y).mp h) _ le_rfl

#print axioms seededReferenceState_clean
#print axioms seededReferenceTape_fiber
end
end JSP960.CriticalQuery.Reference
