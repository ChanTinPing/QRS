module

public import SATEnergyPairTotal
@[expose] public section

/-! The outgoing edges land in reverse order. On the exact prior
zero letters have zero posterior almost surely; they do not introduce
an infinite likelihood ratio into the countable product. -/
noncomputable section
open scoped Classical ENNReal Topology
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport.Pair
open EnergyBridge
variable {d : ℕ} {Γ : SignedReports d}
set_option maxHeartbeats 300000

theorem ratio_lt (hb : ∀ b j,posteriorBarycentre (Γ b : Measure _) j = signedActualEdgeLaw d {j}) :
    ∀ᵐ q ∂law Γ, ∀ j : Letter d,
      edgeRatio j (q 1) * (compactPosteriorCoeff j (q 0) : ℝ≥0∞) ≠ ∞ := by
  apply ae_all_iff.mpr
  intro j
  by_cases he : signedActualEdgeLaw d {j} = 0
  · have hz : ∀ᵐ x ∂(Γ false : Measure _), (compactPosteriorCoeff j x : ℝ≥0∞) = 0 :=
      (lintegral_eq_zero_iff
        (ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff j).continuous.measurable)).mp
          ((hb false j).trans he)
    have hm : MeasurePreserving (fun q : Two d => q 1) (law Γ) (Γ false : Measure _) :=
      measurePreserving_eval (α := fun _ : Fin 2 => CompactPosterior (Letter d))
        (fun k => (incoming Γ k : Measure (CompactPosterior (Letter d)))) 1
    filter_upwards [hm.quasiMeasurePreserving.ae hz] with q hq
    simp only [edgeRatio,hq,ENNReal.zero_div,zero_mul]
    exact ENNReal.zero_ne_top
  · exact Eventually.of_forall fun _ =>
      ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.coe_ne_top he) ENNReal.coe_ne_top

theorem value_eq (j : Letter d) (q : Two d) :
    (edgeRatio j (q 1) * (compactPosteriorCoeff j (q 0) : ℝ≥0∞)).toReal = z j q := by
  simp only [edgeRatio,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.coe_toReal,
    z,readings,Fin.prod_univ_two,portPrior,Measure.real]
  by_cases h : (signedActualEdgeLaw d {j}).toReal = 0
  · simp [h]
  field_simp

theorem pair_eq (hb : ∀ b j,posteriorBarycentre (Γ b : Measure _) j = signedActualEdgeLaw d {j}) :
    pairCharge Γ = ∫ q,cash (∑' j,z j q) ∂law Γ := by
  let X := CompactPosterior (Letter d)
  let f := fun q : X × X => logCharge (edgeZ q.2 q.1)
  have h₁ : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ => X)) (law Γ)
      ((Γ true : Measure X).prod (Γ false : Measure X)) :=
    measurePreserving_piFinTwo (α := fun _ : Fin 2 => X) (fun k => (incoming Γ k : Measure X))
  unfold pairCharge
  rw [← integral_prod_swap]
  refine (h₁.integral_comp' f).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ratio_lt hb] with q hq
  change cash ((∑' j, edgeRatio j (q 1) * (compactPosteriorCoeff j (q 0) : ℝ≥0∞)).toReal) = _
  rw [ENNReal.tsum_toReal_eq hq]
  simp_rw [value_eq]

#print axioms pair_eq
end Response.SATModel.ReverseReport.Pair
