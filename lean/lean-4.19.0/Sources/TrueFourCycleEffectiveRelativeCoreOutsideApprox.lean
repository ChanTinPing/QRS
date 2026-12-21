module

public import TrueFourCycleEffectiveRelativeCoreOutsideChart
public import TrueFourCycleEffectiveRelativeCoreSurvivalTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Catalog
open scoped Classical BigOperators ENNReal Topology
noncomputable section

set_option maxHeartbeats 1800000 in
theorem effective_core_outside_tape_factorial_tail {g : Graph} {os : List Offer}
    (B : Finset Offer) (L n : ℕ) (e : HostEdge g)
    (hw : ∀ q∈os.toFinset,Eligible g q)
    (hn : n=0 ∨ n-1≤L) (t : ClockWindow) {H : ℝ} (hH : 0≤H)
    (hDep : 4*H≤(n:ℝ)+2) :
    let C := physicalCatalog g os.toFinset hw
    let D := effectiveDirectedCoreCatalogue C (fun _=>True) (fun q=>q.val∉B)
    let c := outsideSingleCall (os:=os) B L e
    ∀ (M : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
      Tendsto D.depthMap atTop (𝓝 M) →
      (∀ f,((C.offers f).card:ℝ)≤H) →
      |((Measure.pi (fun _ : Address Unit g (trimOffers os B) L=>clockMeasure))
        {ω | ((callScan c n (t:ℝ)).run ω).2=true}).toReal-D.survive (extendMap M) e t|≤
        H*(2*((2*H)^n/(Nat.factorial (n+1):ℝ))) := by
  intro C D c M hM hRows
  have hTail : ∀ f,((D.offers f).card:ℝ)≤H := by
    intro f
    have hCard : (D.offers f).card≤(C.offers f).card :=
      Finset.card_le_card (effective_directed_core_catalogue_subset C _ _ f)
    exact (by exact_mod_cast hCard : ((D.offers f).card:ℝ)≤(C.offers f).card).trans (hRows f)
  rw [effective_core_outside_tape_reindexed B L n e hw hn t t.property]
  have hPos : 0≤D.survive (D.depthHit n) e t := by
    unfold Catalog.survive
    exact Finset.prod_nonneg (fun q _=>sub_nonneg.mpr ((depthHit_bounds D n e q t t.property).2.trans t.property.2))
  rw [ENNReal.toReal_ofReal hPos]
  exact effective_core_finite_survival_tail D M hM hH hTail n hDep e t

#print axioms effective_core_outside_tape_factorial_tail
end
end JSP960.TrueFourCycle
