module

public import SATEnergyPortTruth
@[expose] public section

/-! Reassemble all public types and marked positions without paying
anything for reports on null records. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.PortHead
open BayesProof
set_option maxHeartbeats 500000

variable {d : ℕ} {Γ : SignedReports d} (s : Bool) (z : Name)

def outLaw (Γ : SignedReports d) (s : Bool) : Measure (CompactPosterior (SignedLiteralEdgeReport d)) :=
  Measure.sum (fun p : RPort d => (nativeLiteralWordSides d).law s {p.1} •
    seatRead Γ s (bayesReader Γ s) p)

theorem full_nn (Γ : SignedReports d) (g : ReadTest d) (hn : ∀ x, 0 ≤ g x) :
    0 ≤ full s z Γ g :=
  integral_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (hn _))

theorem total_single (hΓ : Prior Γ) (g : ReadTest d) (hn : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (full s z Γ g) =
      ∑' w : Word d z, wordRate d s z.1 w *
       (∫⁻ u,ENNReal.ofReal (g (bayesReader Γ s z.1.1 z.1.2 z.2 u))
          ∂tiltedInputs Γ s ⟨⟨z.1.1,w⟩,z.2⟩) := by
  let den := fun u => ∑' w,BayesProof.density Γ s z.1.2 z.2 u w
  let f := fun u => g (bayesReader Γ s z.1.1 z.1.2 z.2 u)
  have hf : Measurable f := g.continuous.measurable.comp (bayesReader_meas Γ s _ _ _)
  have hm : Measurable den := Measurable.tsum (density_meas Γ s z.1.2 z.2)
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (full_int s z hΓ)
  have hint : Integrable (fun u => (den u).toReal * f u) (BayesProof.base Γ s z.2) := by
    apply (hi.mul_const ‖g‖).mono' (hm.ennreal_toReal.mul hf).aestronglyMeasurable
    filter_upwards with u
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) ENNReal.toReal_nonneg
  rw [full,ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (hn _)))]
  have he (w : Word d z) : wordRate d s z.1 w *
      (∫⁻ u, ENNReal.ofReal (f u) ∂tiltedInputs Γ s ⟨⟨z.1.1,w⟩,z.2⟩) =
      ∫⁻ u, BayesProof.density Γ s z.1.2 z.2 u w * ENNReal.ofReal (f u) ∂BayesProof.base Γ s z.2 := by
    simpa only [Measure.restrict_univ] using
      charged_read hΓ s z.1.2 z.2 w hf.ennreal_ofReal MeasurableSet.univ
  refine Eq.trans ?_ (tsum_congr he).symm
  rw [← lintegral_tsum (f:=fun w u => BayesProof.density Γ s z.1.2 z.2 u w * ENNReal.ofReal (f u)) (fun w => ((density_meas Γ s z.1.2 z.2 w).mul hf.ennreal_ofReal).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_total hΓ s z.1.2 z.2] with u hu
  unfold den
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hu,ENNReal.tsum_mul_right]

theorem total_sum (hΓ : Prior Γ) (g : ReadTest d) (hn : ∀ x, 0 ≤ g x) :
    (∫⁻ q, ENNReal.ofReal (g q) ∂outLaw Γ s) =
      ∑' z : Name, ENNReal.ofReal (full s z Γ g) := by
  let h := fun (n : ℕ) (signs : Fin n → Bool) (i : Fin n)
      (w : Fin n → SignedLiteralEdgeReport d) =>
    ∫⁻ u,ENNReal.ofReal (g (bayesReader Γ s n signs i u)) ∂tiltedInputs Γ s ⟨⟨n,w⟩,i⟩
  have he : (∫⁻ q, ENNReal.ofReal (g q) ∂outLaw Γ s) =
      ∑' p : RPort d,(nativeLiteralWordSides d).law s {p.1} *
        h p.1.1 (publicSigns s p.1) p.2 p.1.2 := by
    rw [outLaw,lintegral_sum_measure]
    apply tsum_congr
    intro p
    rw [lintegral_smul_measure,smul_eq_mul,seatRead,
      lintegral_map g.continuous.measurable.ennreal_ofReal (bayesReader_meas _ _ _ _ _)]
  rw [he,grouped d s h,(_root_.tsum_sigma' (α := ENNReal)),(_root_.tsum_sigma' (α := ENNReal))]
  apply tsum_congr
  intro n
  rw [(_root_.tsum_comm (α := ENNReal))]
  apply tsum_congr
  intro signs
  apply tsum_congr
  intro i
  exact (total_single s ⟨⟨n,signs⟩,i⟩ hΓ g hn).symm

#print axioms total_sum
end Response.SATModel.ReverseReport.PortHead
