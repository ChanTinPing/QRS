module

public import CriticalQueryTrueResidualForestChordMarginalSup
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample

/-- kth vertex on the chronological root-to-mark path, clamped at the
distinguished mark once that path ends. Ancestor labels live in the same
typed host homomorphism tree, not in a standalone truncated tree. -/
def forestMarkAncestor : (t : ForestShape)→ForestPosition t→ℕ→ForestPosition t
  | .nil, i, _ => nomatch i
  | .cons _ _, .inl _, _ => .inl ()
  | .cons _ _, .inr (.inl _), 0 => .inl ()
  | .cons c _, .inr (.inl i), k+1 => .inr (.inl (forestMarkAncestor c i k))
  | .cons _ s, .inr (.inr i), k => .inr (.inr (forestMarkAncestor s i k))

theorem forest_mark_ancestor_step_prefix (t : ForestShape) (i : ForestPosition t) (k : ℕ) :
    forestMarkSteps t (forestMarkAncestor t i k) = (forestMarkSteps t i).take (k+1) := by
  induction t generalizing k with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · simp [forestMarkAncestor,forestMarkSteps,List.take_succ_cons]
    · cases k with
      | zero => rfl
      | succ k =>
        change c::forestMarkSteps c (forestMarkAncestor c i k) =
          (c::forestMarkSteps c i).take (k+1+1)
        rw [hc,List.take_succ_cons]
    · exact hs i k

end JSP960.CriticalQuery.FixedSample
