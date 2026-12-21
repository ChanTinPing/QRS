module

public import Response.SAT.Cohere
public import Response.SAT.Poisson
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval)
variable {ρ : Law} {μ : ChannelLaw}

def fullValue : UnitInterval := ⟨1,by simp⟩

def branch (μ : ChannelLaw) : ℕ → ChannelLaw
  | 0 => ⟨Measure.dirac (fullValue,fullValue), inferInstance⟩
  | j+1 => pushPair mult_cont (branch μ j) (pushPair avoid_cont μ μ)

def priorBranch (ρ : Law) : ℕ → Law
  | 0 => ⟨Measure.dirac fullValue, inferInstance⟩
  | j+1 => pushScalar mult_cont (priorBranch ρ j) (pushScalar avoid_cont ρ ρ)

def armPair (d : ℝ) (μ : ChannelLaw) : ChannelLaw := poissonMix d (branch μ)
def armPrior (d : ℝ) (ρ : Law) : Law := poissonMix d (priorBranch ρ)

theorem Calibrated.branch (h : Calibrated ρ μ) (j : ℕ) :
    Calibrated (priorBranch ρ j) (branch μ j) := by
  induction j with
  | zero =>
    intro g _
    change (∫ z : Input, g z.1 ∂Measure.dirac (fullValue,fullValue)) =
        (∫ x, g x ∂Measure.dirac fullValue) ∧
      (∫ z : Input, z.2.val*g z.1 ∂Measure.dirac (fullValue,fullValue)) =
        ∫ x : UnitInterval, x.val*g x ∂Measure.dirac fullValue
    simp
  | succ j ih => exact ih.push (h.push h avoid_cont avoid_affine) mult_cont mult_affine

theorem Calibrated.arm (h : Calibrated ρ μ) (d : ℝ) :
    Calibrated (armPrior d ρ) (armPair d μ) :=
  poisson_calibrated h.branch d
end Response.SAT
#print axioms Response.SAT.Calibrated.arm
