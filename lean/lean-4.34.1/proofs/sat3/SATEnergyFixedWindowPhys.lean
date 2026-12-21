module

public import SATEnergyFixedWindowPayload
public import SATReversePhysicalVariablePalm
public import SATEnergyRestoredPositiveNamedColour
public import SATEnergyActualNegativeWordPalm
@[expose] public section

/-! Campbell's identity for arbitrary Borel tests on the whole
reinserted variable, including all hidden half marks. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ProbabilityTheory
def physProbe (f : ℕ → RootVariableWorld → ℝ≥0∞)
    (i : ℕ) (p : WholeStar) : ℝ≥0∞ :=
  ∫⁻ r,f i (p,r) ∂halfFullKernel (gatherStar p)

theorem physProbe_measurable (f : ℕ → RootVariableWorld → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (i : ℕ) : Measurable (physProbe f i) := by
  let G : RootVariableWorld→ℝ≥0∞ := fun w=>f i w
  have hG : Measurable G := hf i
  have h := hG.lintegral_kernel_prod_right' (κ:=rootedVariableMarkedKernel)
  unfold physProbe
  have hh : Measurable (fun p : WholeStar =>∫⁻ r,f i (p,r)
      ∂halfFullKernel (gatherStar p)) := by
    simpa only [rootedVariableMarkedKernel,Kernel.comap_apply,G] using h
  exact hh

def physTotal (f : ℕ → RootVariableWorld → ℝ≥0∞)
    (p : WholeStar) : ℝ≥0∞ :=
  ∑ i : Fin p.1.1,physProbe f i.val p

theorem physTotal_measurable (f : ℕ → RootVariableWorld → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable (physTotal f) := by
  let F : WholeStar×ℕ→ℝ≥0∞ := fun w=>∑ i : Fin w.2,physProbe f i.val w.1
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun p : WholeStar=>∑ i : Fin n,physProbe f i.val p)
    exact Finset.measurable_sum Finset.univ (fun (i : Fin n) _=>physProbe_measurable f hf i.val)
  exact hF.comp (measurable_id.prodMk (countedDegreeNat_measurable.comp measurable_fst))

def physRestore (f : ℕ → RootVariableWorld → ℝ≥0∞)
    (n : ℕ) (i : Fin (n+1)) (z : (WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf) :
    ℝ≥0∞ :=
  ∫⁻ r,f i.val (restoredLayerVarWorld n i (z,r))
    ∂clauseLegalMeasure (restoredBareOfLayer n z)

theorem physRestore_measurable (f : ℕ → RootVariableWorld → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (n : ℕ) (i : Fin (n+1)) : Measurable (physRestore f n i) := by
  let Z := (WholeClauseHalf×(Fin n→WholeClauseHalf))×CountedReport WholeClauseHalf
  let G := fun w : Z×MarkedTriple=>f i.val (restoredLayerVarWorld n i w)
  have hG : Measurable G := (hf i.val).comp (restoredLayerVarWorld_measurable n i)
  let K := clauseLegalMeasure.comap (restoredBareOfLayer n) (restoredBareOfLayer_measurable n)
  have h := hG.lintegral_kernel_prod_right' (κ:=K)
  unfold physRestore
  exact (show Measurable (fun w : Z=>∫⁻ r,f i.val (restoredLayerVarWorld n i (w,r)) ∂clauseLegalMeasure (restoredBareOfLayer n w)) by
    simpa only [K,Kernel.comap_apply,G] using h)

theorem physProbe_restore (f : ℕ → RootVariableWorld → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (n : ℕ) (i : Fin (n+1)) :
    ∀ᵐ w ∂positiveArmLayerLaw (n+1),
      physProbe f i.val (starFromLayer (n+1) w) =
        physRestore f n i (orderedEdgeEnvironment n i w) := by
  filter_upwards [restoredLayerVarWorld_law n i] with w hw
  let G := f i.val
  have hG : Measurable G := hf i.val
  let z := orderedEdgeEnvironment n i w
  have hM : Measurable (fun r=>restoredLayerVarWorld n i (z,r)) :=
    (restoredLayerVarWorld_measurable n i).comp measurable_prodMk_left
  change (∫⁻ r,G (starFromLayer (n+1) w,r)
      ∂halfFullKernel (gatherStar (starFromLayer (n+1) w))) =
      ∫⁻ r,G (restoredLayerVarWorld n i (z,r)) ∂clauseLegalMeasure (restoredBareOfLayer n z)
  rw [← lintegral_map hG measurable_prodMk_left,← lintegral_map hG hM]
  exact congrArg (fun ν : Measure RootVariableWorld=>∫⁻ p,G p ∂ν) hw.symm

theorem physPalm (f : ℕ → RootVariableWorld → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ p,physTotal f p ∂wholeStarLaw) =
      ENNReal.ofReal Boundary.rate * (∑' n : ℕ,ENNReal.ofReal (Response.ER.poissonMass Boundary.rate n) *
        (((n+1:ℕ):ℝ≥0∞)⁻¹ *
          (∫⁻ z,∑ i : Fin (n+1),physRestore f n i z
            ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure))) := by
  rw [actualStar_integral_positive_layers (physTotal_measurable f hf),
    max_eq_left Boundary.rate_pos.le,tsum_eq_zero_add' (CompleteLattice.summable (α := ℝ≥0∞))]
  have hz : (∫⁻ u : OldArmLayer 0,physTotal f (starFromLayer 0 u) ∂positiveArmLayerLaw 0)=0 := by
    simp [physTotal,starFromLayer]
  rw [show (∫⁻ u : OldArmLayer 0,physTotal f (⟨0,u.1⟩,u.2)
      ∂(piReport wholeChildPrior.toMeasure 0).prod wholeStarArm.toMeasure)=0 from hz,mul_zero,zero_add]
  have hh (n : ℕ) :
      (∫⁻ w : OldArmLayer (n+1),physTotal f (starFromLayer (n+1) w)
        ∂positiveArmLayerLaw (n+1)) =
      ∫⁻ w,∑ i : Fin (n+1),physRestore f n i (orderedEdgeEnvironment n i w)
        ∂positiveArmLayerLaw (n+1) := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.2 (physProbe_restore f hf n)] with w hw
    exact Finset.sum_congr rfl (fun i _=>hw i)
  change (∑' n : ℕ,ENNReal.ofReal (Response.ER.poissonMass Boundary.rate (n+1)) *
      ∫⁻ w : OldArmLayer (n+1),physTotal f (starFromLayer (n+1) w)
        ∂positiveArmLayerLaw (n+1))=_
  simp_rw [hh]
  exact ordered_namedPoisson_sum wholeChildPrior wholeStarArm.toMeasure Boundary.rate
    Boundary.rate_pos.le (physRestore f) (physRestore_measurable f hf)


#print axioms physPalm
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
