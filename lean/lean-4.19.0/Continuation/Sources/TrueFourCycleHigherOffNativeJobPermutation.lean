module

public import TrueFourCycleHigherOffNativePlanStable
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def higherOffSharedJob {s : ℕ} (i : Fin s) : Fin (s+s) :=
  finSumFinEquiv (Sum.inl i)

def higherOffPrivateJob {s : ℕ} (i : Fin s) : Fin (s+s) :=
  finSumFinEquiv (Sum.inr i)

theorem higher_off_job_slots_distinct {s : ℕ} (i j : Fin s) :
    higherOffSharedJob i ≠ higherOffPrivateJob j := by
  intro h
  simpa [higherOffSharedJob,higherOffPrivateJob] using finSumFinEquiv.injective h

theorem higher_off_native_job_reindex {s : ℕ} (j : Fin s) {Y : Type*}
    (before after : Fin (s+s)→Y)
    (h₀ : after (higherOffSharedJob j) = before (higherOffPrivateJob j))
    (h₁ : after (higherOffPrivateJob j) = before (higherOffSharedJob j))
    (hOther : ∀ i : Fin s, i ≠ j →
      after (higherOffSharedJob i) = before (higherOffSharedJob i) ∧
      after (higherOffPrivateJob i) = before (higherOffPrivateJob i)) :
    ∀ z,after z=before (Equiv.swap (higherOffSharedJob j) (higherOffPrivateJob j) z) := by
  intro z
  let e : Fin s ⊕ Fin s ≃ Fin (s+s) := finSumFinEquiv
  obtain ⟨z,rfl⟩ := e.surjective z
  cases z with
  | inl i =>
    change after (higherOffSharedJob i)=_
    by_cases h : i=j
    · subst i
      change after (higherOffSharedJob j) =
        before (Equiv.swap (higherOffSharedJob j) (higherOffPrivateJob j) (higherOffSharedJob j))
      rw [Equiv.swap_apply_left]
      exact h₀
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · exact (hOther i h).1
      · intro he
        exact h (Sum.inl.inj (e.injective he))
      · exact higher_off_job_slots_distinct i j
  | inr i =>
    change after (higherOffPrivateJob i)=_
    by_cases h : i=j
    · subst i
      change after (higherOffPrivateJob j) =
        before (Equiv.swap (higherOffSharedJob j) (higherOffPrivateJob j) (higherOffPrivateJob j))
      rw [Equiv.swap_apply_right]
      exact h₁
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · exact (hOther i h).2
      · exact Ne.symm (higher_off_job_slots_distinct j i)
      · intro he
        exact h (Sum.inr.inj (e.injective he))

theorem higher_off_native_two_job_reindex_excess {O C : Type*} {s : ℕ}
    {g : Graph} {os : List Offer} (P : Presentation O C g os)
    (seen : Finset ℕ) (seed : Finset Edge) (j : Fin s)
    (before after : Fin (s+s)→List (Action C O))
    (h₀ : after (higherOffSharedJob j) = before (higherOffPrivateJob j))
    (h₁ : after (higherOffPrivateJob j) = before (higherOffSharedJob j))
    (hOther : ∀ i : Fin s, i ≠ j →
      after (higherOffSharedJob i) = before (higherOffSharedJob i) ∧
      after (higherOffPrivateJob i) = before (higherOffPrivateJob i))
    (hB : Chronology P seen (List.ofFn before).flatten)
    (hA : Chronology P seen (List.ofFn after).flatten)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) :
    (extraSnapshot P seed seen (List.ofFn after).flatten).card =
      (extraSnapshot P seed seen (List.ofFn before).flatten).card :=
  higher_off_pooled_excess_stable_under_job_reindexing P seen seed (s+s) before after
    (Equiv.swap (higherOffSharedJob j) (higherOffPrivateJob j))
    (higher_off_native_job_reindex j before after h₀ h₁ hOther) hB hA hHost hCanon hSeed

#print axioms higher_off_native_two_job_reindex_excess
end
end JSP960.TrueFourCycle
