module

public import TrueFourCycleIndependentOffShortBadPhysicalSuccessorCard
@[expose] public section
namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The enrolled set can grow by at most one per earlier actual move.
This does not require those earlier moves to have fresh labels. -/
theorem off_short_backward_seen_fold_card
    {G : Graph} {T : Finset Offer} (B : List (OffFreshBackwardMove G T)) :
    ∀ s : OffFreshBackwardState G,
      (B.foldl offFreshShortBackwardEnroll s).2.card≤s.2.card+B.length := by
  induction B with
  | nil => intro s; simp
  | cons b B ih =>
    intro s
    have hI := ih (offFreshShortBackwardEnroll s b)
    have hAdd : (offFreshShortBackwardEnroll s b).2.card≤s.2.card+1 :=
      Finset.card_insert_le _ _
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem off_short_actual_first_bad_successor_width
    {G : Graph} {T : Finset Offer} (B : List (OffFreshBackwardMove G T))
    (s : OffFreshBackwardState G) (j : ℕ) (x y : ℕ) :
    (offShortBadPhysicalSuccessors T x y ((B.take j).foldl offFreshShortBackwardEnroll s).2).card≤
      2*(s.2.card+j) := by
  refine (off_short_bad_physical_successors_card T x y _).trans ?_
  apply Nat.mul_le_mul_left
  have h := off_short_backward_seen_fold_card (B.take j) s
  rw [List.length_take] at h
  omega

end
end JSP960.TrueFourCycle
