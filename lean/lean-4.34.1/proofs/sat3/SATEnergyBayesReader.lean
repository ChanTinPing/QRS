module

public import SATReversePhysicalWordBase
public import SATEnergyCountableRead
@[expose] public section

/-! A deterministic readout at each public profile and entering slot,
using the same punctured likelihood as the fitted finite experiment. -/
noncomputable section
open scoped Classical ENNReal NNReal
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport
variable {d : ℕ} (Γ : SignedReports d) (side : Bool)

def bayesReader : PortReader d :=
  fun _ signs i u => countableRead (fun w => w i) (BayesProof.density Γ side signs i u)

theorem bayesReader_read (n : ℕ) (signs : Fin n → Bool) (i : Fin n)
    (u : OtherSlots i → CompactPosterior (SignedLiteralEdgeReport d)) (j : SignedLiteralEdgeReport d) :
    (compactPosteriorCoeff j (bayesReader Γ side n signs i u) : ℝ≥0∞) =
      (∑' w, if w i=j then BayesProof.density Γ side signs i u w else 0) /
        (∑' w, BayesProof.density Γ side signs i u w) := by
  rw [bayesReader,countableRead_read]
  unfold readMass binMass
  apply congrArg (fun x : ℝ≥0∞ => x / ∑' w, BayesProof.density Γ side signs i u w)
  apply tsum_congr
  intro w
  by_cases e : w i = j <;> simp [e]

theorem bayesReader_meas (n : ℕ) (signs : Fin n → Bool) (i : Fin n) :
    Measurable (bayesReader Γ side n signs i) := by
  apply measurable_countableRead
  intro w
  unfold BayesProof.density
  apply measurable_const.mul
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_fun_prod
  intro k _
  exact ((NNReal.continuous_coe.measurable.comp
      (compactPosteriorCoeff (w k.val)).continuous.measurable).comp
    (measurable_pi_apply k)).div measurable_const

#print axioms bayesReader_read
#print axioms bayesReader_meas
end Response.SATModel.ReverseReport
