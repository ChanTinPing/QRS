module

public import SATEnergyPortMass
public import SATEnergyPortLifted
@[expose] public section

/-! Finite head inequalities determine the full conditional law. We first
increase the finite sets of live words, then the family of public marks.
No uniform control of the fitted alphabet is assumed. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.PortHead
open BayesProof
set_option maxHeartbeats 500000
variable {d : ℕ} {Γ : SignedReports d} (s : Bool)

def Valid (Γ : SignedReports d) (s : Bool) : Prop :=
  ∀ g : ReadTest d, Lifted g → (∀ x, 0 ≤ g x) →
    ∀ U : Finset Name, ∀ T : ∀ z : Name, Finset (Live d s z),
      (∑ z ∈ U,part s z Γ g (T z)) ≤ testBound Γ s g

theorem bound (hΓ : Prior Γ) (hv : Valid Γ s) (g : ReadTest d) (hg : Lifted g)
    (hn : ∀ x, 0 ≤ g x) : (∫ q,g q ∂outLaw Γ s) ≤ testBound Γ s g := by
  apply le_of_all_finite s hΓ g hn
  intro U
  let R := ∀ z : Name, Finset (Live d s z)
  have he (z : Name) : Tendsto (fun T : R => T z) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    let T₀ := Function.update (fun t : Name => (∅ : Finset (Live d s t))) z B
    filter_upwards [eventually_ge_atTop T₀] with T hT
    simpa only [T₀,Function.update_self] using hT z
  have hh : Tendsto (fun T : R => ∑ z ∈ U,part s z Γ g (T z)) atTop
      (𝓝 (∑ z ∈ U,full s z Γ g)) :=
    tendsto_finsetSum _ (fun z _ => (part_limit s z hΓ g).comp (he z))
  exact le_of_tendsto hh (Eventually.of_forall (hv g hg hn U))

theorem unconditional (hΓ : Prior Γ) (hv : Valid Γ s) :
    Unconditional Γ s (bayesReader Γ s) := by
  let c := 3 * ENNReal.ofReal Boundary.density
  let μ := (Γ s : Measure (CompactPosterior (SignedLiteralEdgeReport d)))
  have hct : c < ∞ := ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  have mass : (c • μ) Set.univ = c := by rw [_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]
  let : IsFiniteMeasure (outLaw Γ s) := ⟨(total_mass s hΓ).trans_lt hct⟩
  let : IsFiniteMeasure (c • μ) := ⟨mass.trans_lt hct⟩
  change c • μ = outLaw Γ s
  symm
  apply lifted_ext ((total_mass s hΓ).trans mass.symm)
  intro g hg hn
  refine (bound s hΓ hv g hg hn).trans_eq ?_
  rw [integral_smul_measure,smul_eq_mul]
  simp only [c,ENNReal.toReal_mul,ENNReal.toReal_ofReal Boundary.density_pos.le,
    ENNReal.toReal_ofNat,testBound,μ]

theorem countable_of_valid (hΓ : Prior Γ) (hv : ∀ b, Valid Γ b) : CountableBayes d Γ := by
  refine ⟨hΓ,fun b => ?_⟩
  have hb := reader_bayes hΓ b (bayesReader Γ b) (bayesReader_meas Γ b) (bayesReader_read Γ b)
  exact ⟨_,bayesReader_meas Γ b,
    disintegrate hΓ b _ (bayesReader_meas Γ b) hb (unconditional b hΓ (hv b)),hb⟩

#print axioms countable_of_valid
end Response.SATModel.ReverseReport.PortHead
