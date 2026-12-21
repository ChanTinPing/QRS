module

public import TrueFourCycleEffectiveRelativeCoreOutsideTape
public import TrueFourCycleEffectiveRelativeCoreTrimLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Catalog
open scoped Classical BigOperators ENNReal Topology
noncomputable section

set_option maxHeartbeats 1200000 in
theorem effective_core_outside_tape_reindexed {g : Graph} {os : List Offer}
    (B : Finset Offer) (L n : ℕ) (e : HostEdge g)
    (hw : ∀ q∈os.toFinset,Eligible g q)
    (hn : n=0 ∨ n-1≤L) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    let C := physicalCatalog g os.toFinset hw
    let D := effectiveDirectedCoreCatalogue C (fun _=>True) (fun q=>q.val∉B)
    let c := outsideSingleCall (os:=os) B L e
    (Measure.pi (fun _ : Address Unit g (trimOffers os B) L=>clockMeasure))
      {ω | ((callScan c n t).run ω).2=true} =
      ENNReal.ofReal (D.survive (D.depthHit n) e t) := by
  intro C D c
  have hEq := effective_core_trimFinset_eq os B
  have htrim : ∀ q∈(trimOffers os B).toFinset,Eligible g q := by
    intro q hq
    rw [hEq] at hq
    exact hw q (Finset.mem_filter.mp hq).1
  have hF (Q : Finset Offer) (hQ : Q=os.toFinset.filter (fun a=>a∉B))
      (hq : ∀ q∈Q,Eligible g q) :
      let E := physicalCatalog g Q hq
      E.survive (E.depthHit n) e t=D.survive (D.depthHit n) e t := by
    subst Q
    obtain ⟨hRow,hL,hR⟩ := effective_core_trim_chart g os.toFinset B hw
    exact effective_core_reindex_survival D _ _ hRow _ _
      (fun x a z=>effective_core_reindex_depth_hit D _ _ hRow hL hR n x a z) e t
  rw [effective_core_outside_tape_exact B L n e htrim hn t ht,
    hF _ hEq htrim]

#print axioms effective_core_outside_tape_reindexed
end
end JSP960.TrueFourCycle
