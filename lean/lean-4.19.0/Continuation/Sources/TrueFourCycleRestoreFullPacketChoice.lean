module

public import TrueFourCycleRestorePacketCoverage
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter MeasureTheory
open scoped Classical Topology
noncomputable section

/-- The only prefix dichotomy used for the first-excess integral is the
    common certified guard and the literal induced support. Its accepted
    probability is not divided out. -/
theorem eventually_restore_literal_packet_with_full_coverage :
    ∀ᶠ n : ℕ in atTop, ∀ a b c d : Fin n, ∀ F : Finset Edge,
      ∃ cfg : ∀ w : PrefixTrace (lowerCommonSteps n),
        Option (RestoreRimPrefixPacket a b c d (physicalCompleteOffers n)
          (host (physicalCompleteGraph n) w) F F.card (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4))),
      ∀ w : PrefixTrace (lowerCommonSteps n),
        traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) w →
        restoreRimSeed (host (physicalCompleteGraph n) w) a b c d=F →
        ∃ R,cfg w=some R ∧ (∀ e : HostEdge (host (physicalCompleteGraph n) w),
          e.val∈restoreRimSeed (host (physicalCompleteGraph n) w) a b c d ↔ ∃ i,R.edges i=e) := by
  filter_upwards [eventually_higher_off_original_good_prefix 0 (by norm_num) 48] with n hGood
  intro a b c d F
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let see := restoreRimVertices a b c d
  let W := PrefixTrace (lowerCommonSteps n)
  let cfg (w : W) : Option (RestoreRimPrefixPacket a b c d T (host g w) F F.card
      (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4))) :=
    if h : traceGood (nativeC4Strong n) 0 g w ∧ restoreRimSeed (host g w) a b c d=F then
      let hP := hGood.2.2 w h.1 see (restore_rim_labels_card a b c d)
      some (restoreRimPacketOfHost a b c d T (host g w) F h.2
        (fun e he=>hP.1.canonical e (List.mem_toFinset.mp he)) hP.1.bounded _ _
        (by rw [restore_external_suffix_eq_registered_roster]; exact hP.2.2))
    else none
  refine ⟨cfg,?_⟩
  intro w hw hF
  have h : traceGood (nativeC4Strong n) 0 g w ∧ restoreRimSeed (host g w) a b c d=F := ⟨hw,hF⟩
  unfold cfg
  rw [dite_eq_left h]
  refine ⟨_,rfl,?_⟩
  exact restore_packet_of_host_covers_all a b c d T (host g w) F h.2 _ _ _ _ _

end
end JSP960.TrueFourCycle
