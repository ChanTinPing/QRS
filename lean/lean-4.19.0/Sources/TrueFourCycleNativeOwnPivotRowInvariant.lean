module

public import TrueFourCycleNativeNamedRouteOrder
@[expose] public section

/-! An actual paid retained row need not record which of the two
versions in its leg gave the positive call. Once the onward
private word is cut, a pivot swap is invisible throughout every
retained candidate's full read cone. This says nothing about the
two *different* active legs' hybrid banks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)
local notation "Addr" => Address (HostEdge g) g (trimOffers os ban) B
local notation "Cl" => Call (HostEdge g) g (trimOffers os ban) B

theorem actual_retained_paid_row_invariant_under_own_pivot_swap
    (c : Cl) (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (q : ℕ) (hCap : c.history.back.length+q≤B) (t : ℝ)
    (pivot : EffectiveScopedBase g os B ban)
    (hP : ∀ e a,pivot=.inr (e,a) → addressGateWord a<+:ter e)
    (X Y : EffectiveScopedBase g os B ban→ℝ)
    (hEq : ∀ a,a≠pivot → X a=Y a) :
    let row := retainedSideCatalog {ter c.root} c
    let key : Addr→EffectiveScopedBase g os B ban :=
      fun a=>.inr (a.1.root,unitAddressOfTagged a)
    privateRowPass row q t (X∘key) ↔ privateRowPass row q t (Y∘key) := by
  classical
  intro row key
  rw [private_row_pass_iff,private_row_pass_iff]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro ha
  have hVa (p : Addr) (hp : p∈Cone a) : key p≠pivot := by
    intro hh
    have pAvoid := initial_fresh_pins_avoid_tagged_cones ban (fun _ : Unit=>c) ter
      (fun _ : Unit=>()) (fun _ : Unit=>a) (fun _=>ha) (fun _ : Unit=>pivot)
      (fun _=>hP)
    exact pAvoid () () p hp hh.symm
  have hC : a.1.history.back.length+q≤B := by
    rw [(catalog_mem.mp (retainedSideCatalog_subset _ _ ha)).1]
    exact hCap
  have hRaw : rawFailed a q (X∘key) ↔ rawFailed a q (Y∘key) := by
    change rawFailed a q (fun p=>X (key p)) ↔ rawFailed a q (fun p=>Y (key p))
    unfold rawFailed
    rw [branch_congr a q hC (fun p=>X (key p)) (fun p=>Y (key p)) (fun p hp=>hEq _ (hVa p hp))]
  simpa only [Function.comp_apply,hEq _ (hVa a (self_cone _))] using
    (imp_congr_right (fun _=>hRaw) :
      (Y (key a)<t → rawFailed a q (X∘key)) ↔ (Y (key a)<t → rawFailed a q (Y∘key)))

end
end JSP960.TrueFourCycle

