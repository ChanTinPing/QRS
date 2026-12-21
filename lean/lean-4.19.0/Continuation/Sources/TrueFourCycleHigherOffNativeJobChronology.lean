module

public import TrueFourCycleHigherOffNativeJobPermutation
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Literal, typed replica traces have Chronology for every clock array.
No good-clock or once-only-read hypothesis is needed here. -/
theorem higher_off_physical_jobs_chronology {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ} (hi : ∀ U∈os,Eligible g U)
    (root : Fin s→Call Root g os B) (k : ℕ) (seen : Finset ℕ)
    (hRoot : ∀ i,coversFocus seen (physicalCall (root i)).focus)
    (x : OfferType os×Fin (s+1)→ℝ) :
    Chronology (actualPresentation Root g os B hi) seen
      (mixedTrace (actualPresentation Root g os B hi) k (higherOffPhysicalJobs root x)) := by
  apply mixedTrace_chronology
  intro J hJ
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
  exact hRoot (higherOffRootIndex s i)

theorem higher_off_mixedTrace_eq_flatten {O C V : Type*} [LinearOrder V]
    {g : Graph} {os : List Offer} (P : Presentation O C g os) (k : ℕ)
    (jobs : List (MixedJob O C V)) :
    mixedTrace P k jobs = (jobs.map (mixedJobTrace P k)).flatten := by
  induction jobs with
  | nil => rfl
  | cons J Js ih =>
    change mixedJobTrace P k J ++ mixedTrace P k Js = _
    rw [ih]
    rfl

theorem higher_off_native_physical_jobs_excess_invariant {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ} (hi : ∀ U∈os,Eligible g U)
    (root : Fin s→Call Root g os B) (k : ℕ) (seen : Finset ℕ) (seed : Finset Edge)
    (hRoot : ∀ i,coversFocus seen (physicalCall (root i)).focus)
    (x y : OfferType os×Fin (s+1)→ℝ) (j : Fin s)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset) :
    let P := actualPresentation Root g os B hi
    let tr (z : OfferType os×Fin (s+1)→ℝ) (i : Fin (s+s)) :=
      mixedJobTrace P k (higherOffPhysicalJob root z i)
    tr y (higherOffSharedJob j)=tr x (higherOffPrivateJob j) →
    tr y (higherOffPrivateJob j)=tr x (higherOffSharedJob j) →
    (∀ i : Fin s,i≠j →
      tr y (higherOffSharedJob i)=tr x (higherOffSharedJob i) ∧
      tr y (higherOffPrivateJob i)=tr x (higherOffPrivateJob i)) →
    (extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs root y))).card =
      (extraSnapshot P seed seen (mixedTrace P k (higherOffPhysicalJobs root x))).card := by
  intro P tr h₀ h₁ hOther
  have hf (z : OfferType os×Fin (s+1)→ℝ) :
      mixedTrace P k (higherOffPhysicalJobs root z)=(List.ofFn (tr z)).flatten := by
    rw [higher_off_mixedTrace_eq_flatten]
    simp only [higherOffPhysicalJobs,List.map_ofFn]
    rfl
  have hc (z : OfferType os×Fin (s+1)→ℝ) := higher_off_physical_jobs_chronology hi root k seen hRoot z
  have hc' (z : OfferType os×Fin (s+1)→ℝ) :
      Chronology P seen (List.ofFn (tr z)).flatten := hf z ▸ hc z
  rw [hf y,hf x]
  exact higher_off_native_two_job_reindex_excess P seen seed j (tr x) (tr y)
    h₀ h₁ hOther (hc' x) (hc' y) hHost hCanon hSeed

#print axioms higher_off_native_physical_jobs_excess_invariant
end
end JSP960.TrueFourCycle
