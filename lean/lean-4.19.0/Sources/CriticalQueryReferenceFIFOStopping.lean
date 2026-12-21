module

public import CriticalQueryReferenceFIFORowReadout
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V E S : Type*} [DecidableEq V]

theorem AnchoredExposure.trace_agreement_prefix (F : AnchoredExposure V E S) (x y : E→Bool)
    (n : ℕ) (s : S) (h : F.readTrace x n s=F.readTrace y n s) :
    ∀ m≤n,F.run x m s=F.run y m s := by
  induction n generalizing s with
  | zero =>
    intro m hm
    have : m=0 := Nat.eq_zero_of_le_zero hm
    subst m
    rfl
  | succ n ih =>
    have hn : F.next x s=F.next y s := by
      unfold AnchoredExposure.next
      cases he : F.query s with
      | none => simp
      | some e =>
        have hBit : y e=x e := (F.trace_fiber_iff x y (n+1) s).mp h.symm _ _
          (by simp [AnchoredExposure.readTrace,he])
        simp [hBit]
    have ht : F.readTrace x n (F.next x s)=F.readTrace y n (F.next x s) := by
      cases he : F.query s with
      | none => simpa only [AnchoredExposure.readTrace,he,Option.elim,←hn] using h
      | some e =>
        simp only [AnchoredExposure.readTrace,he,Option.elim,←hn,List.cons.injEq] at h
        exact h.2
    intro m hm
    cases m with
    | zero => rfl
    | succ m =>
      simpa only [AnchoredExposure.run,←hn] using ih _ ht m (Nat.le_of_succ_le_succ hm)

variable (F : AnchoredExposure V E S) (stop : ℕ→S→Prop)

def referenceStopAt (H : ℕ) (x : E→Bool) (s : S) : ℕ := by
  classical
  exact Nat.find (show ∃ k,k=H ∨ stop k (F.run x k s) from ⟨H,Or.inl rfl⟩)

def referenceStoppedTape (H : ℕ) (x : E→Bool) (s : S) : ℕ×List (E×Bool) :=
  let n := referenceStopAt F stop H x s
  (n,F.readTrace x n s)

theorem reference_stopAt_le (H : ℕ) (x : E→Bool) (s : S) :
    referenceStopAt F stop H x s≤H := by
  classical
  apply Nat.find_min'
  exact Or.inl rfl

theorem reference_stopAt_spec (H : ℕ) (x : E→Bool) (s : S) :
    referenceStopAt F stop H x s=H ∨
      stop (referenceStopAt F stop H x s) (F.run x (referenceStopAt F stop H x s) s) := by
  classical
  exact Nat.find_spec (show ∃ k,k=H ∨ stop k (F.run x k s) from ⟨H,Or.inl rfl⟩)

/-- Freeze the value of the stopping time, not the future.  The exact
stopped fiber is identical to the corresponding fixed-time fine fiber,
because everything deciding whether to stop in that prefix is already
determined by it.  The timestamp is part of the tape. -/
theorem reference_stop_fiber_iff (H : ℕ) (x y : E→Bool) (s : S) :
    referenceStoppedTape F stop H y s=referenceStoppedTape F stop H x s ↔
      let n := referenceStopAt F stop H x s
      F.readTrace y n s=F.readTrace x n s := by
  classical
  let n := referenceStopAt F stop H x s
  let m := referenceStopAt F stop H y s
  change (m,F.readTrace y m s)=(n,F.readTrace x n s)↔_
  constructor
  · intro h
    have hh := congrArg Prod.snd h
    have h₁ : m=n := congrArg Prod.fst h
    change F.readTrace y n s=F.readTrace x n s
    rwa [h₁] at hh
  · intro ht
    change F.readTrace y n s=F.readTrace x n s at ht
    have hAgree := F.trace_agreement_prefix y x n s ht
    have hm : m≤n := by
      have hx := reference_stopAt_spec F stop H x s
      change n=H ∨ stop n (F.run x n s) at hx
      apply Nat.find_min'
      rwa [hAgree n le_rfl]
    have hn : n≤m := by
      have hy := reference_stopAt_spec F stop H y s
      change m=H ∨ stop m (F.run y m s) at hy
      apply Nat.find_min'
      rwa [←hAgree m hm]
    simp only [hm.antisymm hn,ht]

def refFIFOLateEmpty (start i : ℕ) (s : RefFIFOState V) : Prop :=
  start ≤ i ∧ s.queue=[] ∧ s.scan=none

theorem reference_late_empty_if_unforced (R : Finset V) (roots : List V) (cap start H : ℕ)
    (x : Finset V→Bool)
    (h : referenceStopAt (referenceFIFO R roots cap) (refFIFOLateEmpty start) H x refFIFOStart < H) :
    let F := referenceFIFO R roots cap
    let n := referenceStopAt F (refFIFOLateEmpty start) H x refFIFOStart
    let t := F.run x n refFIFOStart
    start≤n ∧ t.queue=[] ∧ t.scan=none :=
  (reference_stopAt_spec (referenceFIFO R roots cap) (refFIFOLateEmpty start) H x refFIFOStart).resolve_left h.ne

end
end JSP960.CriticalQuery.Reference
