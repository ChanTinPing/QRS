module

public import TrueFourCycleForwardPositiveOld
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
variable {O C : Type*} {g : Graph} {os : List Offer}

/-- Ignoring assay descendants may reduce old-mark count, never increase it.
This allows counting the original forward word with its own two-parent
birth log while charging repetition against the full supported scans. -/
theorem word_only_enrollment_subset_paid
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (seen seen' : Finset ℕ) (hs : seen⊆seen') :
    advance P seen (forwardPaidCompilation P 0 jobs) ⊆
      advance P seen' (forwardPaidCompilation P k jobs) := by
  induction jobs generalizing seen seen' with
  | nil => simpa [forwardPaidCompilation] using hs
  | cons J tail ih =>
      simp only [forwardPaidCompilation,List.flatMap_cons,advance_append]
      apply ih
      simp only [forwardPaidBlock,advance_cons,stepSeen_read,stepSeen_invoke,timed,advance_nil]
      exact (Finset.insert_subset_insert _ hs).trans (advance_extends P _ _)

theorem word_only_old_jobs_subset_paid
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (seen : Finset ℕ) :
    forwardOldJobs P 0 seen jobs ⊆ forwardOldJobs P k seen jobs := by
  intro i hi
  apply Finset.mem_filter.mpr
  obtain ⟨hu,hold⟩ := Finset.mem_filter.mp hi
  exact ⟨hu,word_only_enrollment_subset_paid P k (jobs.take i.val) seen seen
    Finset.Subset.rfl hold⟩

end JSP960.TrueFourCycle
