module

public import TrueFourCycleEffectiveRelativeCoreLifeRelative
public import TrueFourCycleSeedDisabledCalibration
@[expose] public section

/-! The physical relative-cut estimate is on the full suffix list. The
owner's cone moment is on the seed-disabled suffix. Transport the literal
outside call by equality of the two trimmed lists, preserving order and
the occurrence-address product law, not just the offer finset. -/
namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeRebasedOutsideMass {g : Graph}
    (os : List Offer) (L d : ℕ) (e : HostEdge g) (t : ℝ) : ℝ :=
  ((Measure.pi (fun _ : Address Unit g os L=>clockMeasure))
    {f | ((callScan (rootCall (os:=os) (L:=L) () {e}) d t).run f).2=true}).toReal

theorem native_seed_disabled_outside_call_mass_eq_full_ban {g : Graph}
    (all : Finset Offer) (seed : Offer) (ban : Finset Offer) (L d : ℕ)
    (e : HostEdge g) (t : ℝ) :
    let os := seedDisabledCatalog all g seed
    let c := outsideSingleCall (os:=os) ban L e
    let os' := suffixCatalog all g
    let full := ({seed}:Finset Offer)∪ban
    let c' := outsideSingleCall (os:=os') full L e
    ((Measure.pi (fun _ : Address Unit g (trimOffers os ban) L=>clockMeasure))
      {f | ((callScan c d t).run f).2=true}).toReal =
    ((Measure.pi (fun _ : Address Unit g (trimOffers os' full) L=>clockMeasure))
      {f | ((callScan c' d t).run f).2=true}).toReal := by
  intro os c os' full c'
  change nativeRebasedOutsideMass (trimOffers os ban) L d e t =
    nativeRebasedOutsideMass (trimOffers os' full) L d e t
  have hList : trimOffers os ban=trimOffers os' full := by
    change trimOffers (trimOffers (suffixCatalog all g) {seed}) ban =
      trimOffers (suffixCatalog all g) (({seed}:Finset Offer)∪ban)
    exact trimOffers_twice _ _ _
  rw [hList]

theorem native_seed_disabled_cone_port_life_relative_from_full {g : Graph}
    (all : Finset Offer) (seed : Offer) (ban : Finset Offer) (L d : ℕ) (e : HostEdge g)
    {t m ε a : ℝ} (ht : t < 2) (hm : 0 < m) (ha : a ≤ ε * m)
    (hFull :
      let os := suffixCatalog all g
      let B := ({seed}:Finset Offer)∪ban
      let c := outsideSingleCall (os:=os) B L e
      |((Measure.pi (fun _ : Address Unit g (trimOffers os B) L=>clockMeasure))
        {f | ((callScan c (d+1) t).run f).2=true}).toReal-m|≤61480*ε*|m|+a) :
    |offLifetimeTail (nativeEffectivePortLifeLaw (os:=seedDisabledCatalog all g seed) (B:=L)
      ban d e) t/m-1|≤61481*ε := by
  apply effective_core_native_port_life_relative ban d e ht hm ha
  dsimp only at hFull ⊢
  have hEq := native_seed_disabled_outside_call_mass_eq_full_ban all seed ban L (d+1) e t
  dsimp only at hEq
  rw [hEq]
  exact hFull

end
end JSP960.TrueFourCycle
