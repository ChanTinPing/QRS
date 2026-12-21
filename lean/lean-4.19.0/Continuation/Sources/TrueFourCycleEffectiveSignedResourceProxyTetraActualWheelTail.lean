module

public import TrueFourCycleEffectiveSignedResourceProxyTetraActualWheelChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

theorem effective_proxy_tetra_actual_tuple_prefix_tail_eventually {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℝ,0<L →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun g=>if L*(N:ℝ)*(lowerCommonD N)^3≤
          ((effectiveProxyTetraOccupiedTuples N (liveProposals (physicalCompleteOffers N) g) g).card:ℝ)
          then 1 else 0) (lowerCommonSteps N) 0 (physicalCompleteGraph N)≤2/L := by
  filter_upwards [effective_occupied_wheel_prefix_tail_eventually 0 ha] with N hN L hL
  refine (guardedHostMean_mono _ _ _ (fun g=>if L*(N:ℝ)*(lowerCommonD N)^3≤effectiveCountOccupiedWheels N 0 g then 1 else 0) (fun g=>?_) _ _ _).trans ?_
  · dsimp only
    split
    · rename_i h
      rw [if_pos (h.trans (effective_proxy_tetra_actual_tuple_count_le_wheels N _ g))]
    · split <;> norm_num
  · simpa using hN L hL

#print axioms effective_proxy_tetra_actual_tuple_prefix_tail_eventually
end
end JSP960.TrueFourCycle

