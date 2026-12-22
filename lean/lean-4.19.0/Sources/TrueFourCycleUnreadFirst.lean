module

public import TrueFourCycleStoppedConflict
public import BookSingleSurvivalObservable
@[expose] public section

/-! The original first-read change of variables already stops at
the first alias. It fixes every private address not read by the
nonconflicting prefix, including the proposed alias itself.
This is a pointwise locality statement, not conditional iid
of arbitrarily selected suffixes. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival.Continuous JSP960.BookSingleSurvival.Observable
noncomputable section

variable {O K V A : Type*} [DecidableEq O] [DecidableEq K]

theorem encode_stopped_same (kind : O → K) (P : Program O V A)
    (s : Seen O K) (x : Tape O K V) :
    encode kind (stopBeforeConflict kind s P) s x = encode kind P s x := by
  induction P generalizing s x with
  | stop a => rfl
  | ask o next ih =>
    cases hs : s (kind o) with
    | none =>
      simp only [stopBeforeConflict,hs,encode]
      exact ih (x (.inl o)) _ _
    | some p =>
      by_cases hp : p = o
      · simp only [stopBeforeConflict,hs,hp,ite_true,encode]
        exact ih (x (.inr (kind o))) _ _
      · simp [stopBeforeConflict,hs,hp,encode]

theorem decode_stopped_same (kind : O → K) (P : Program O V A)
    (s : Seen O K) (x : Tape O K V) :
    decode kind (stopBeforeConflict kind s P) s x = decode kind P s x := by
  have h := encode_decode kind (stopBeforeConflict kind s P) s x
  rw [encode_stopped_same] at h
  have hk := congrArg (decode kind P s) h
  simpa only [decode_encode] using hk

theorem trace_plan_fixes_unread_left (kind : O → K)
    (qs : List O) (s : Seen O K) {a : O} (ha : a ∉ qs) :
    tracePlan kind qs s (.inl a) = .inl a := by
  induction qs generalizing s with
  | nil => rfl
  | cons o qs ih =>
    have hne : a ≠ o := fun h => ha (h.symm ▸ List.mem_cons_self)
    have hTail : a ∉ qs := fun h => ha (List.mem_cons_of_mem _ h)
    cases hs : s (kind o) with
    | none =>
      simp only [tracePlan,hs,Equiv.trans_apply,ih _ hTail]
      exact Equiv.swap_apply_of_ne_of_ne (by simpa using hne) (by simp)
    | some p =>
      by_cases hp : p = o
      · simpa only [tracePlan,hs,hp,ite_true] using ih s hTail
      · simp [tracePlan,hs,hp]

theorem original_first_read_preserves_unseen_private
    (kind : O → K) (P : Program O V A) (x : Tape O K V) {a : O}
    (ha : a ∉ ((stopBeforeConflict kind (fun _ => none) P).run (fun o => x (.inl o))).1) :
    encode kind P (fun _ => none) x (.inl a) = x (.inl a) := by
  rw [←encode_stopped_same kind P,encode_equals_plan,encodePlan_eq_tracePlan,
    trace_plan_fixes_unread_left kind _ _ ha]

end
end JSP960.TrueFourCycle
