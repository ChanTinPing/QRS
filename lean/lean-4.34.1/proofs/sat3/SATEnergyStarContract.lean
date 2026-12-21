module

public import SATEnergyClauseBitLaw
public import SATEnergyPairTransfer
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


abbrev clauseStamp : PublicType := ⟨3,fun _ => false⟩

def varPoint (Γ : SignedReports d) (f : Flag → ℝ) (err : ℕ → ℝ)
    (g : ∀ m n, rawPair m n → ℝ) : Prop :=
  ∀ m n, ∀ᵐ x ∂pairLaw m n,
    (∫ r, starPrice Γ false (armTicket m n) (actualVariableSignedWord d (pairStar x,r)).2 -
      log (typeRate d false (armTicket m n)).toReal ∂rootedVariableMarkedKernel (pairStar x)) ≤
    (∫ r, (∑ j : Fin n,f (vFlag false j.val (pairStar x,r))) +
      (∑ j : Fin m,f (vFlag true j.val (pairStar x,r))) ∂rootedVariableMarkedKernel (pairStar x)) +
        g m n x + err (n+m)

def clausePoint (Γ : SignedReports d) (f : Flag → ℝ) (err : ℕ → ℝ)
    (g : cWorld → ℝ) : Prop :=
  ∀ᵐ x ∂groundC,
    (∫ r, starPrice Γ true clauseStamp (actualClauseSignedWord d (insideC x r)).2 -
      log (typeRate d true clauseStamp).toReal ∂clauseLegalMeasure (tripleC x)) ≤
    (∫ r, ∑ j,f (cFlag j (insideC x r)) ∂clauseLegalMeasure (tripleC x)) +
      g x + err 3

#print axioms varPoint
#print axioms clausePoint
end Response.SATModel.ReverseReport.Cavity
