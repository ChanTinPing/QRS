module

public import TrueFourCycleRestoreNativeCompleteWord
public import TrueFourCycleRestoreMissingSlot
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog
open MeasureTheory
noncomputable section

/-- Use the finite physical OfferType roster as the right tape alphabet.
    The geometric equality of the underlying Offer labels suffices for
    the conflict predicate on that finite alphabet, but no iid law on the
    infinite universe of Offer is constructed. -/
theorem restore_finite_kind_noConflict {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (L : List (Address Root g os B))
    (h : NoConflict (fun o=>o.2.val) L) :
    NoConflict (fun o=>o.2) L := by
  intro o ho p hp he
  exact h o ho p hp (congrArg Subtype.val he)

theorem restore_native_tape_full_measured
    {Root : Type*} [Fintype Root] [DecidableEq Root]
    {g : Graph} {os : List Offer} {B : ℕ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : ℕ) (t : ℝ) (cs : List (Call Root g os B)) :
    let Addr := Address Root g os B
    ∃ F : Tape Addr (OfferType os) ℝ → Tape Addr (OfferType os) ℝ,
      MeasurePreserving F (PriorityClockLaw.clockMeasure μ) (PriorityClockLaw.clockMeasure μ) ∧
      ∀ x : Tape Addr (OfferType os) ℝ,
        let phys := fun o : Addr=>x (.inr o.2)
        let priv := fun o : Addr=>F x (.inl o)
        NoConflict (fun o=>o.2.val)
          ((restoreAllScanners (catalog ∘ nextCall) K t (cs.map catalog)).run phys).1 →
        ∀ r∈cs,∀ s≤t,
          (timed phys catalog nextCall K r s).2=(timed priv catalog nextCall K r s).2 := by
  classical
  intro Addr
  let kind (o : Addr) : OfferType os := o.2
  let P := restoreAllScanners (catalog ∘ nextCall) K t (cs.map catalog)
  let get (x : Tape Addr (OfferType os) ℝ) (o : Addr) := x (.inr (kind o))
  have hG (o : Addr) : Measurable (fun x=>get x o) := measurable_pi_apply _
  have hM : MeasurableFibers (fun x : Tape Addr (OfferType os) ℝ=>(P.run (get x)).1) :=
    (restore_all_scanner_measurable get hG (catalog ∘ nextCall) K t (cs.map catalog)).comp Prod.fst
  obtain ⟨F,hLaw,hEq⟩ := restore_first_read_measured_on_good μ kind P hM
  refine ⟨F,hLaw,?_⟩
  intro x phys priv hFree r hr s hs
  have hPins := (hEq x (restore_finite_kind_noConflict _ hFree)).2
  exact restore_replay_all_off_horizons catalog nextCall K t phys priv cs r hr s hs hPins

end
end JSP960.TrueFourCycle
