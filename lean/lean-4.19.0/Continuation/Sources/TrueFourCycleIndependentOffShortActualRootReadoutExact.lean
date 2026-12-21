module

public import TrueFourCycleIndependentOffShortActualFiniteRowExpandPorts
public import TrueFourCycleIndependentOffShortFixedHeadClockBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

/-- Compatible positive ancestry, with the literal paired leading
price in place of each native coefficient. The common depth of this
cell is k+1; the signed model mass counts the last birth only once. -/
def offShortActualCompatibleLeadingRow
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (h : ℝ) : ℝ :=
  2*(∑ τ∈liveProposals (physicalCompleteOffers N) G,∑ k∈range (J+1),
    ∑ z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort,
      let a := z.2.1.1.length-(k+1)
      let b := z.2.1.2.length-(k+1)
      ((-1:ℝ)^(k+1+a+b))*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1)

def offShortActualRootRelativeDebt
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial h : ℝ) : ℝ :=
  2*offShortActualOneOrientedRow N d B L J G base e hSort dial-
    offShortActualCompatibleLeadingRow N d B L J G base e hSort h

def offShortActualRootRelaxationDebt
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (h : ℝ) : ℝ :=
  offShortActualCompatibleLeadingRow N d B L J G base e hSort h+
    degreeGateModelQ h 1*offShortActualFiniteKernelRow N d L (J+1) G h e

def offShortActualRootKernelTail
    (N d L J : ℕ) (G : Graph) (h : ℝ) (e : CutEdge G) : ℝ :=
  degreeGateModelQ h 1*(offShortActualInfiniteKernelRow N d L G h e-
    offShortActualFiniteKernelRow N d L (J+1) G h e)

/-- Exact same-root readout with every operand fixed to the literal
native lists and the concrete physical forcing. Nonlinear coefficient
calibration, relaxation (including the two finite cut boundaries),
and exponential-tail payment are three separately signed residuals. -/
theorem off_short_actual_root_readout_exact
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial h : ℝ) :
    2*offShortActualOneOrientedRow N d B L J G base e hSort dial =
    -(degreeGateModelQ h 1*offShortActualInfiniteKernelRow N d L G h e)+
      (offShortActualRootRelativeDebt N d B L J G base e hSort dial h+
        offShortActualRootRelaxationDebt N d B L J G base e hSort h+
        offShortActualRootKernelTail N d L J G h e) := by
  unfold offShortActualRootRelativeDebt offShortActualRootRelaxationDebt offShortActualRootKernelTail
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
