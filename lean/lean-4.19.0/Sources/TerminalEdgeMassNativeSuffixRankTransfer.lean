module

public import TerminalEdgeMassNativeSuffixAnnealed
public import TrueFourCycleNativeTerminalRankTransfer
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open MeasureTheory Set Filter
open JSP960.PriorityClockLaw (chamber)
open scoped BigOperators ENNReal Topology
noncomputable section

def nativeTerminalEdgeMassScore (n : ℕ) (g : Graph) : ℝ :=
  ((c4PhaseHost n g).card:ℝ)

def nativeTerminalEdgeMassMean (n : ℕ) (T : Finset Offer) (g : Graph) : ℝ :=
  let lab := c4SuffixLabel T g
  rootMean JSP960.BookPrivateCavity.clockMeasure
    (phaseEdgeCount n _ g (fun j => (lab j).val) )

set_option maxHeartbeats 900000 in
theorem exact_suffix_edge_mass_functional (n : ℕ) (T : Finset Offer) (g : Graph) (F : ℝ→ℝ) :
    let lab := c4SuffixLabel T g
    let d := Fintype.card (OfferType (suffixCatalog T g))
    (∫ x,F (phaseEdgeCount n d g (fun i => (lab i).val)  x) ∂
      (PriorityClockLaw.clockMeasure JSP960.BookPrivateCavity.clockMeasure)) =
    mean (suffixLaw T g) (fun r => F (nativeTerminalEdgeMassScore n (suffixTerminal T g r) )) := by
  classical
  intro lab d
  apply integral_priority_with_label lab
  intro e x hx
  change F (phaseEdgeCount n d g (fun i => (lab i).val)  x) =
      F (nativeTerminalEdgeMassScore n (suffixTerminal T g (e.trans lab)) )
  unfold phaseEdgeCount c4PhaseOutput nativeTerminalEdgeMassScore suffixTerminal terminalGraph
  rw [phase_order_on_priority_chamber (fun i => (lab i).val) x e hx]
  rfl

theorem native_terminal_edge_variance_rank_exact (n : ℕ) (T : Finset Offer) (g : Graph) :
    nativeTerminalEdgeVariance n T g  =
      mean (suffixLaw T g) fun r =>
        (nativeTerminalEdgeMassScore n (suffixTerminal T g r) -nativeTerminalEdgeMassMean n T g )^2 :=
  exact_suffix_edge_mass_functional n T g  (fun z => (z-nativeTerminalEdgeMassMean n T g )^2)

end
end JSP960.TrueFourCycle


