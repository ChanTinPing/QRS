module

public import BookPrivateCavityWheelTraceBridge
public import TrueFourCycleEffectiveEucCompression
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open Matrix
open scoped BigOperators
noncomputable section
noncomputable local instance : DecidableEq Offer := Classical.decEq _

abbrev effectivePhysicalSpoke (g : Graph) (u : GraphVertex g) :=
  {e : CutEdge g // endpointOf e.1 u.1}

def effectivePhysicalLink (g : Graph) (u : GraphVertex g) (D : ℝ) :
    Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ := fun e f =>
  if offEndpoint u.1 e.1.1 ≠ offEndpoint u.1 f.1.1 ∧
    edge (offEndpoint u.1 e.1.1) (offEndpoint u.1 f.1.1) ∈ g.toFinset then D⁻¹ else 0

theorem effective_physical_link_on_spokes
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a∈os) (hsorted : ∀ e∈g.toFinset, e.1<e.2)
    (D : ℝ) (u : GraphVertex g) (e f : effectivePhysicalSpoke g u) :
    (localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) u)
      (EuclideanSpace.single f.1 1) e.1 =
    effectivePhysicalLink g u D e f := by
  rw [physicalLink_entry]
  have h := actual_link_spokes g os hw hpool hsorted u e.1 f.1
  simp only [e.property,f.property,true_and] at h
  simp only [effectivePhysicalLink]
  split <;> split <;> simp_all

#print axioms effective_physical_link_on_spokes
end
end JSP960.TrueFourCycle
