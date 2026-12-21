module

public import BookJointSurvivalZeroCanonical
public import BookJointSurvivalCombineChecks
@[expose] public section

/-! True canonical zero-extra success is bounded by independent
occurrence success for the same complete root book. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog
open FirstRead MeasureTheory

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem actual_zero_extra_clock_mass
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hinit : ∀ T ∈ os, Eligible g T)
    (fuel : ℕ) (t : ℝ) (cs : List (Call Root g os L))
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, fuel + c.history.back.length ≤ L+1)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootDis : ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → Disjoint (physicalCall c).focus (physicalCall d).focus) :
    PriorityClockLaw.clockMeasure μ
      {x : Tape (Address Root g os L) (OfferType os) ℝ |
        ((Eager.book (catalog ∘ nextCall) fuel (cs.map fun c => (t,catalog c))).run
          (fun o => x (.inr o.2))).2 = true ∧
        extraSnapshot (actualPresentation Root g os L hinit) seed seen
          (timedBook (fun o => x (.inr o.2)) catalog nextCall fuel t cs).1 = ∅}
      ≤ PriorityClockLaw.clockMeasure μ
      {x : Tape (Address Root g os L) (OfferType os) ℝ |
        ((Eager.book (catalog ∘ nextCall) fuel (cs.map fun c => (t,catalog c))).run
          (fun o => x (.inl o))).2 = true} := by
  classical
  let O := Address Root g os L
  let K := OfferType os
  let realRead : Tape O K ℝ → O → ℝ := fun x o => x (.inr o.2)
  let privRead : Tape O K ℝ → O → ℝ := fun x o => x (.inl o)
  let program := Eager.book (catalog ∘ nextCall) fuel (cs.map fun c => (t,catalog c))
  have hR := (eager_book_measurable realRead (fun o => measurable_pi_apply (Sum.inr o.2))
    (catalog ∘ nextCall) fuel (cs.map fun c => (t,catalog c))).comp Prod.fst
  have hP := (eager_book_measurable privRead (fun o => measurable_pi_apply (Sum.inl o))
    (catalog ∘ nextCall) fuel (cs.map fun c => (t,catalog c))).event (fun q => q.2 = true)
  refine (measure_mono ?_).trans (continuous_upper_of_measurable_trace μ (fun o : O => o.2)
    program (fun q => q.2 = true) hR hP)
  intro x hx
  refine ⟨hx.1,?_⟩
  have h := actual_zero_extra_noConflict hinit (realRead x) fuel t cs seed seen
    hCanon hSeed hEnabled hDistinct hDepth hRoots hRootDis hx.2
  intro o ho p hp he
  exact h o ho p hp (congrArg Subtype.val he)

end JSP960.BookJointSurvival.Timeline
