module

public import SATReverseLiveWordReply
public import SATReverseCountableConditionalTV
@[expose] public section

/-! The single-sided approximation interface. In particular, a clause
reader is not allowed to depend on the sign of the distinguished edge. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Response.SATModel.EnergyBridge Filter
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {Γ : SignedReports d}

def sameForward (s : Bool) (a b : SignedLiteralEdgeReport d) : Prop :=
  if s then edgeLastClause d a.2 = edgeLastClause d b.2
  else a.1=b.1 ∧ edgeLastVariable d a.2 = edgeLastVariable d b.2

abbrev HalfReader (d : ℕ) :=
  Bool → SignedLiteralEdgeReport d → ProbabilityMeasure (Output d)

def OneSided (K : HalfReader d) : Prop := ∀ s a b,sameForward s a b → K s a=K s b

def reportError (h : CountableFixed d Γ) (K : HalfReader d) (s : Bool) : ℝ :=
  ∫ a, jointEventTV (h.reply s a : Measure (Output d)) (K s a : Measure (Output d))
    ∂signedActualEdgeLaw d

def SingleSide : Prop :=
  ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,∀ (Δ : SignedReports n) (h : CountableFixed n Δ),
    ∃ K : HalfReader n, OneSided K ∧ ∀ s,reportError h K s ≤ ε

theorem OneSided.variable {K : HalfReader d} (h : OneSided K)
    (a b : SignedLiteralEdgeReport d) (hs : a.1=b.1)
    (he : edgeLastVariable d a.2=edgeLastVariable d b.2) : K false a=K false b :=
  h false a b ⟨hs,he⟩

theorem OneSided.clause {K : HalfReader d} (h : OneSided K)
    (a b : SignedLiteralEdgeReport d) (he : edgeLastClause d a.2=edgeLastClause d b.2) :
    K true a=K true b := h true a b he

#print axioms OneSided.clause
end Response.SATModel.ReverseReport
