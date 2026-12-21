module

public import SATEnergyProjectiveTrajectory
public import SATEnergyWindowMarginals
public import SATEnergyFieldWindowBorel
@[expose] public section

/-!
# A common probability law for the real bare windows

The finite windows are the two actual signed Poisson lists with independent
bare children, not abstract input distributions. The common measure
contains their compatible fields at all depths. No warning bit,
microbatch history, or endogeny of that field is asserted here.
-/
noncomputable section
open MeasureTheory Response.SATModel
namespace Response.SATModel.EnergyBridge

def windowMeasure (n : ℕ) : Measure (FieldWindow n) := (bareWindowLaw n).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (windowMeasure n) := by
  unfold windowMeasure
  infer_instance

def wholeBareLaw : Measure ((n : ℕ) → FieldWindow n) :=
  projectiveTrajectory windowMeasure coarseWindow

instance : IsProbabilityMeasure wholeBareLaw := by
  unfold wholeBareLaw
  infer_instance

theorem wholeBareLaw_window (n : ℕ) :
    Measure.map (fun p : (n : ℕ) → FieldWindow n => p n) wholeBareLaw = windowMeasure n :=
  all_window_marginals windowMeasure coarseWindow coarseWindow_meas bareWindowLaw_projective n

theorem wholeBareLaw_coherent :
    ∀ᵐ p ∂wholeBareLaw, ∀ n,p n = coarseWindow n (p (n+1)) :=
  all_windows_cohere windowMeasure coarseWindow coarseWindow_meas bareWindowLaw_projective

theorem wholeBareLaw_readField (n : ℕ) :
    Measure.map (fun p : (n : ℕ) → FieldWindow n => windowField n (p n)) wholeBareLaw =
      Boundary.prior.toMeasure := by
  change Measure.map (windowField n ∘ (fun p : (k : ℕ) → FieldWindow k => p n)) wholeBareLaw = _
  rw [← Measure.map_map (windowField_meas n) (measurable_pi_apply n),wholeBareLaw_window]
  exact windowField_marginal n

theorem wholeBareLaw_sameRootField :
    ∀ᵐ p ∂wholeBareLaw, ∀ n,windowField n (p n) = p 0 := by
  filter_upwards [wholeBareLaw_coherent] with p hp
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (coarseWindow_preserves_field n (p (n+1))).symm.trans
      ((congrArg (windowField n) (hp n).symm).trans ih)

theorem wholeBareLaw_readArms (n : ℕ) :
    Measure.map (fun p : (k : ℕ) → FieldWindow k => windowArms n (p (n+1))) wholeBareLaw =
      Response.SAT.independent (Response.SAT.armPrior Boundary.rate Boundary.prior)
        (Response.SAT.armPrior Boundary.rate Boundary.prior) := by
  change Measure.map (windowArms n ∘ (fun p : (k : ℕ) → FieldWindow k => p (n+1))) wholeBareLaw = _
  rw [← Measure.map_map (windowArms_measurable n) (measurable_pi_apply (n+1)),wholeBareLaw_window]
  exact windowArms_real_law n

#print axioms wholeBareLaw_window
#print axioms wholeBareLaw_coherent
#print axioms wholeBareLaw_sameRootField
#print axioms wholeBareLaw_readArms
end Response.SATModel.EnergyBridge