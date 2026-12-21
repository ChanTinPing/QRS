module

public import SATReversePhysicalWordDensity
public import SATEnergyCountableBayes
@[expose] public section

/-! On each public atom the normalized countable reader is the
posterior itself, not merely a measurable simulator of the marginal. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATModel.EnergyBridge Set Filter
namespace Response.SATModel.ReverseReport.BayesProof

variable {d n : ℕ} {Γ : SignedReports d}

theorem charged_read (hΓ : Prior Γ) (s : Bool) (signs : Fin n → Bool) (i : Fin n)
    (w : Fin n → SignedLiteralEdgeReport d)
    {g : Input d i → ℝ≥0∞} (hg : Measurable g) {T : Set (Input d i)} (hT : MeasurableSet T) :
    wordRate d s ⟨n,signs⟩ w * (∫⁻ u in T,g u ∂tiltedInputs Γ s ⟨⟨n,w⟩,i⟩) =
      ∫⁻ u in T,density Γ s signs i u w * g u ∂base Γ s i := by
  by_cases hw : wordRate d s ⟨n,signs⟩ w=0
  · simp [density,hw]
  rw [tilted_density hΓ s signs i w hw,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (ratio_meas Γ s i w) hg hT,
    ← lintegral_const_mul _ ((ratio_meas Γ s i w).mul hg)]
  apply lintegral_congr
  intro u
  exact (mul_assoc _ _ _).symm

theorem charged_event (hΓ : Prior Γ) (s : Bool) (signs : Fin n → Bool) (i : Fin n)
    (w : Fin n → SignedLiteralEdgeReport d) (j : SignedLiteralEdgeReport d)
    {T : Set (Input d i)} (hT : MeasurableSet T) :
    wordRate d s ⟨n,signs⟩ w * (if w i=j then tiltedInputs Γ s ⟨⟨n,w⟩,i⟩ T else 0) =
      ∫⁻ u in T, (if w i=j then density Γ s signs i u w else 0) ∂base Γ s i := by
  by_cases he : w i=j
  · simpa [he] using charged_read hΓ s signs i w (measurable_const (a:=(1:ℝ≥0∞))) hT
  · simp [he]

theorem bayes_identity (hΓ : Prior Γ) (s : Bool) (signs : Fin n → Bool) (i : Fin n)
    (j : SignedLiteralEdgeReport d)
    {g : Input d i → ℝ≥0∞} (hg : Measurable g)
    (hr : ∀ u,g u=(∑' w : Fin n → SignedLiteralEdgeReport d,if w i=j then density Γ s signs i u w else 0)/(∑' w : Fin n → SignedLiteralEdgeReport d,density Γ s signs i u w))
    {T : Set (Input d i)} (hT : MeasurableSet T) :
    (∑' w : Fin n → SignedLiteralEdgeReport d,wordRate d s ⟨n,signs⟩ w * ∫⁻ u in T,g u ∂tiltedInputs Γ s ⟨⟨n,w⟩,i⟩) =
      ∑' w : Fin n → SignedLiteralEdgeReport d,wordRate d s ⟨n,signs⟩ w * (if w i=j then tiltedInputs Γ s ⟨⟨n,w⟩,i⟩ T else 0) := by
  have hi (w : Fin n → SignedLiteralEdgeReport d) :
      Measurable (fun u=>if w i=j then density Γ s signs i u w else 0) := by
    split
    · exact density_meas Γ s signs i w
    · exact measurable_const
  simp_rw [fun w=>charged_read hΓ s signs i w hg hT,fun w=>charged_event hΓ s signs i w j hT]
  rw [← lintegral_tsum (f:=fun w u=>density Γ s signs i u w * g u) (fun w=>((density_meas Γ s signs i w).mul hg).aemeasurable),
     ← lintegral_tsum (fun w=>(hi w).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_total hΓ s signs i)] with u hu
  rw [ENNReal.tsum_mul_right,hr]
  by_cases hz : (∑' w : Fin n → SignedLiteralEdgeReport d,density Γ s signs i u w)=0
  · have h0 : (∑' w : Fin n → SignedLiteralEdgeReport d,if w i=j then density Γ s signs i u w else 0)=0 := by
      refine le_antisymm (le_trans ((_root_.tsum_le_tsum (α := ENNReal)) fun w=>?_) hz.le) bot_le
      split
      · exact le_rfl
      · exact bot_le
    rw [hz,zero_mul,h0]
  · rw [ENNReal.mul_div_cancel hz hu]

theorem reader_bayes (hΓ : ∀ s j, posteriorBarycentre (Γ s : Measure _) j = signedActualEdgeLaw d {j})
    (s : Bool) (f : PortReader d) (hm : ∀ n signs i, Measurable (f n signs i))
    (hr : ∀ (n : ℕ) (signs : Fin n → Bool) (i : Fin n) (u : Input d i) (j : SignedLiteralEdgeReport d),
      (compactPosteriorCoeff j (f n signs i u) : ℝ≥0∞) =
        (∑' w : Fin n → SignedLiteralEdgeReport d,if w i=j then density Γ s signs i u w else 0) /
        (∑' w : Fin n → SignedLiteralEdgeReport d,density Γ s signs i u w)) : PortBayes Γ s f := by
  intro n signs i j T hT
  exact bayes_identity hΓ s signs i j
    (ENNReal.continuous_coe.measurable.comp ((compactPosteriorCoeff j).continuous.measurable.comp
      (hm n signs i))) (fun u=>hr n signs i u j) hT

#print axioms reader_bayes
end Response.SATModel.ReverseReport.BayesProof
