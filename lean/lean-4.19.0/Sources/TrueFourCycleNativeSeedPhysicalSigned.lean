module

public import TrueFourCycleCanonicalSeedSixRaw
public import TrueFourCyclePhysicalPivotCutoff
@[expose] public section

/-! Connect the history used by the priced certificate to the true
physical survival observable, without changing any clock priorities.
The actual list need not be in Finset.toList's enumeration order. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem openedOrder_strict_prefix_actual (R : List Offer) (clock : Offer→ℝ)
    (hR : R.Nodup) (hI : InjOn clock {u | u∈R}) (t : ℝ) (ht : t≤1)
    (hNo : ∀ T∈R,clock T≠t) :
    prior clock t (openedOrder R clock 1) = openedOrder R clock t := by
  rw [openedOrder_prefix hR clock hI ht]
  unfold ChronologicalScan.prior
  rw [List.filter_append]
  have hA : ∀ u ∈ openedOrder R clock t, decide (clock u < t) = true := by
    intro u hu
    have h := (mem_openedOrder R clock t u).mp hu
    exact decide_eq_true (lt_of_le_of_ne h.2 (hNo u h.1))
  have hB : ∀ u ∈ (openedOrder R clock 1).filter (fun u => decide (t < clock u)),
      ¬ decide (clock u < t) = true := by
    intro u hu h
    exact lt_asymm (of_decide_eq_true (List.mem_filter.mp hu).2) (of_decide_eq_true h)
  rw [List.filter_eq_self.mpr hA,List.filter_eq_nil_iff.mpr hB,List.append_nil]

theorem native_seed_capped_scan_eq_physical {g : Graph} {os : List Offer} {d B k : ℕ}
    (hi : ∀ T∈os, Eligible g T) (hg : g.Nodup) (hos : os.Nodup)
    (label : Fin d ≃ OfferType os) (e : HostEdge g) (t : ℝ) (ht : t≤1)
    (y : Fin d→ℝ) (hy : Function.Injective y) (hU : ∀ j,y j≤1)
    (hNo : ∀ j,y j≠t)
    (hRaw : ¬rawOfferWalkWithin os.toFinset (queryClock label y) k) :
    braceScanRoot (actualPresentation Unit g os B hi) label k (nativeTerminalRoot B e) t y =
      physicalRootFunction label g e.val t y := by
  let P := actualPresentation Unit g os B hi
  let r := nativeTerminalRoot (os:=os) B e
  let R := os.toFinset.toList
  let clock := queryClock label y
  have hI : InjOn clock {u | u∈R} := queryClock_inj label y hy
  have hN : R.Nodup := Finset.nodup_toList _
  have hOrd : (actualQueryOrder label y).Perm os := by
    have hPerm : R.Perm os := by
      apply (List.perm_ext_iff_of_nodup hN hos).mpr
      simp [R]
    exact (actualQueryOrder_perm label y hU).trans hPerm
  have hPrior : prior clock t (actualQueryOrder label y) = openedOrder R clock t := by
    apply openedOrder_strict_prefix_actual R clock hN hI t ht
    intro U hR
    have he : U∈os.toFinset := Finset.mem_toList.mp hR
    simpa only [clock,queryClock,rosterClock,dite_eq_left he] using hNo (label.symm ⟨U,he⟩)
  have hBool := scannerVisits_eq_physical_focus P hg clock (actualQueryOrder label y)
    hOrd (openedOrder_sorted hN clock hI 1) k r t
    (genuine_rawReach_excluded_by_offer_cap P clock k r t hRaw)
    (by intro T; change (none : Option Offer) = some T → _; simp)
  have hEquiv : (scannerVisits (P.catalog ∘ P.next) (clock ∘ P.kind) k t (P.catalog r)).2 = true ↔
      e.val∈(scan g (openedOrder R clock t)).1 := by
    rw [hBool]
    unfold ChronologicalScan.focusAlive ChronologicalScan.untouched
    rw [hPrior]
    change (∀ f∈(physicalCall r).focus,f∈(scan g (openedOrder R clock t)).1) ↔ _
    rw [nativeTerminalRoot_focus]
    simp
  change pathBoolWeight (scannerVisits (P.catalog ∘ P.next) (clock ∘ P.kind) k t (P.catalog r)).2 =
    pind (e.val∈(scan g (openedOrder R clock t)).1)
  by_cases h : e.val∈(scan g (openedOrder R clock t)).1
  · simp only [hEquiv.mpr h,pathBoolWeight,h,pind,ite_true]
  · have he := Bool.eq_false_iff.mpr (hEquiv.not.mpr h)
    simp only [he,pathBoolWeight,h,pind,ite_false,Bool.false_eq_true]

theorem seed_disabled_catalog_nodup (all : Finset Offer) (g : Graph) (T : Offer) :
    (seedDisabledCatalog all g T).Nodup :=
  (Finset.nodup_toList _).sublist (seed_disabled_catalog_sublist all g T)

end
end JSP960.TrueFourCycle

