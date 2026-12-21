module

public import TrueFourCycleHigherOffActualRootIsolation
public import TrueFourCycleHigherOffTimedReplay
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Perm.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Actual timed tape obtained by addressing a single physical replica.
Missing addresses are impossible here: every address projects to the
genuine typed masked-catalogue coordinate. -/
def higherOffSelectedGet {O : Type*} {os : List Offer} {W : ℕ}
    (kind : O→OfferType os) (r : OfferType os×Fin W→ℝ) (w : Fin W) (o : O) : ℝ :=
  r (kind o,w)

theorem higher_off_selected_timed_trace_swap {O C : Type*} {os : List Offer}
    {W : ℕ} (kind : O→OfferType os) (r : OfferType os×Fin W→ℝ)
    (a b : Fin W) (mask : Finset Offer) (catalog : C→List O) (next : O→C)
    (fuel : ℕ) (root : C) (t : ℝ)
    (ha : ∀ o∈reads (timed (higherOffSelectedGet kind r a) catalog next fuel root t).1,
      (kind o).val∈mask)
    (hb : ∀ o∈reads (timed (higherOffSelectedGet kind r b) catalog next fuel root t).1,
      (kind o).val∈mask) :
    let r' := r ∘ higherOffKeywisePerm (fun U=>if U∈mask then Equiv.swap a b else Equiv.refl _)
    timed (higherOffSelectedGet kind r' a) catalog next fuel root t =
      timed (higherOffSelectedGet kind r b) catalog next fuel root t ∧
    timed (higherOffSelectedGet kind r' b) catalog next fuel root t =
      timed (higherOffSelectedGet kind r a) catalog next fuel root t := by
  intro r'
  constructor
  · symm
    apply higher_timed_congr_on_reads
    intro o ho
    simp [r',higherOffSelectedGet,higherOffKeywisePerm,hb o ho]
  · symm
    apply higher_timed_congr_on_reads
    intro o ho
    simp [r',higherOffSelectedGet,higherOffKeywisePerm,ha o ho]

/-- A different active job is entirely unchanged, including its actual
invocation sequence. A third slot needs no disjointness condition; for
the shared slot, disjointness from the selected two traces suffices. -/
theorem higher_off_timed_other_job_stable {O C : Type*} {os : List Offer}
    {W : ℕ} (kind : O→OfferType os) (r : OfferType os×Fin W→ℝ)
    (a b w : Fin W) (mask : Finset Offer) (catalog : C→List O) (next : O→C)
    (fuel : ℕ) (root : C) (t : ℝ)
    (hRead : ∀ o∈reads (timed (higherOffSelectedGet kind r w) catalog next fuel root t).1,
      (kind o).val∉mask ∨ (w≠a ∧ w≠b)) :
    let r' := r ∘ higherOffKeywisePerm (fun U=>if U∈mask then Equiv.swap a b else Equiv.refl _)
    timed (higherOffSelectedGet kind r' w) catalog next fuel root t =
      timed (higherOffSelectedGet kind r w) catalog next fuel root t := by
  intro r'
  symm
  apply higher_timed_congr_on_reads
  intro o ho
  rcases hRead o ho with h|⟨h₁,h₂⟩
  · simp [r',higherOffSelectedGet,higherOffKeywisePerm,h]
  · by_cases h : (kind o).val∈mask
    · simp [r',higherOffSelectedGet,higherOffKeywisePerm,h,
        Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · simp [r',higherOffSelectedGet,higherOffKeywisePerm,h]

theorem higher_off_advance_of_action_permutation {O C : Type*}
    {g : Graph} {os : List Offer} (P : JSP960.BookSingleSurvival.Actual.Presentation O C g os)
    (seen : Finset ℕ) {xs ys : List (Action C O)} (h : xs.Perm ys) :
    advance P seen xs=advance P seen ys := by
  rw [advance_eq_seenAfter,advance_eq_seenAfter]
  unfold seenAfter
  have hInv : (invocations xs).Perm (invocations ys) := h.filterMap _
  have hKey := (hInv.map (fun p=>visit P p.1 p.2)).map PivotVisit.third
  congr 1
  ext z
  simp only [List.mem_toFinset]
  exact hKey.mem_iff

theorem higher_off_pooled_excess_stable_under_job_reindexing {O C : Type*}
    {g : Graph} {os : List Offer} (P : JSP960.BookSingleSurvival.Actual.Presentation O C g os)
    (seen : Finset ℕ) (seed : Finset Edge) (J : ℕ)
    (tr tr' : Fin J→List (Action C O)) (σ : Equiv.Perm (Fin J))
    (hT : ∀ j,tr' j=tr (σ j))
    (h₁ : Chronology P seen (List.ofFn tr).flatten)
    (h₂ : Chronology P seen (List.ofFn tr').flatten)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) :
    (extraSnapshot P seed seen (List.ofFn tr').flatten).card =
      (extraSnapshot P seed seen (List.ofFn tr).flatten).card := by
  have hp : (List.ofFn tr').Perm (List.ofFn tr) := by
    rw [show tr'=tr ∘ σ from funext hT]
    exact σ.ofFn_comp_perm tr
  have hE := higher_off_advance_of_action_permutation P seen hp.flatten
  rw [h₂.extraSnapshot_eq P hHost hCanon hSeed,h₁.extraSnapshot_eq P hHost hCanon hSeed]
  apply higher_off_same_enrollment_same_excess
    (h₂.birthLog P hHost hCanon hSeed) (h₁.birthLog P hHost hCanon hSeed) rfl rfl rfl
  rw [h₂.birthLog_enrolled P hHost hCanon hSeed,
    h₁.birthLog_enrolled P hHost hCanon hSeed,hE]

#print axioms higher_off_pooled_excess_stable_under_job_reindexing
#print axioms higher_off_advance_of_action_permutation
#print axioms higher_off_selected_timed_trace_swap
#print axioms higher_off_timed_other_job_stable
end
end JSP960.TrueFourCycle
