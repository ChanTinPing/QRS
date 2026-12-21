module

public import SATEnergyFixedWindowPhys
@[expose] public section

/-! Transfer a complete, untruncated test of the reflected occurrences
whenever it transforms covariantly on the assembled selected star. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ProbabilityTheory

def armSum (s : Bool) (f : ℕ → RootVariableWorld → ℝ≥0∞) (w : RootVariableWorld) :=
  ∑ i : Fin (originalSignArm w.1 s).1, f i.val w

theorem armSum_m (s : Bool) {f : ℕ → RootVariableWorld → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (armSum s f) := by
  let F : RootVariableWorld × ℕ → ℝ≥0∞ := fun w => ∑ i : Fin w.2,f i.val w.1
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun w : RootVariableWorld => ∑ i : Fin n, f i.val w)
    exact Finset.measurable_sum Finset.univ (fun i _ => hf i.val)
  exact hF.comp (measurable_id.prodMk
    ((countedDegreeNat_measurable.comp (originalSignArm_measurable s)).comp measurable_fst))

theorem armSum_int (s : Bool) {f : ℕ → RootVariableWorld → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w,armSum s f w ∂rootedVariableMarkedLaw) =
    ∫⁻ p,(∑ i : Fin (originalSignArm p s).1,physProbe f i.val p) ∂wholeStarLaw := by
  rw [rootedVariableMarkedLaw,Measure.lintegral_compProd (armSum_m s hf)]
  apply lintegral_congr
  intro p
  rw [rootedVariableMarkedKernel,Kernel.comap_apply]
  exact lintegral_finsetSum (Finset.univ : Finset (Fin (originalSignArm p s).1))
    (f:=fun i r=>f i.val (p,r)) (fun i _=>(hf i.val).comp measurable_prodMk_left)

def Flips (f g : ℕ → RootVariableWorld → ℝ≥0∞) : Prop :=
  ∀ p : WholeStar, ∀ r : ChildHistoryFamily (gatherStar p), ∀ j : Fin p.2.1,
    f j.val (p,assembledHalf _ r) =
      g j.val (p.swap,assembledHalf _ (swapStarChildReports p r))

theorem armSum_reflect {f g : ℕ → RootVariableWorld → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) (hc : Flips f g) :
    (∫⁻ w,armSum false f w ∂rootedVariableMarkedLaw) =
      ∫⁻ p,physTotal g p ∂wholeStarLaw := by
  rw [armSum_int false hf]
  change (∫⁻ p,(∑ i : Fin p.2.1,physProbe f i.val p) ∂wholeStarLaw) = _
  have hswap : MeasurePreserving (Prod.swap : WholeStar→WholeStar) wholeStarLaw wholeStarLaw :=
    Measure.measurePreserving_swap
  have hE : (∫⁻ p,(∑ i : Fin p.2.1,physProbe f i.val p) ∂wholeStarLaw) =
      ∫⁻ p,physTotal g p.swap ∂wholeStarLaw := by
    apply lintegral_congr_ae
    filter_upwards [actualHalf_selectedPhysicalChildren,
      hswap.quasiMeasurePreserving.ae actualHalf_selectedPhysicalChildren] with p hOld hSwap
    change (∑ j : Fin p.2.1,physProbe f j.val p) =
      (∑ j : Fin p.2.1,physProbe g j.val p.swap)
    apply Finset.sum_congr rfl
    intro j _
    unfold physProbe
    rw [hOld,hSwap,← selectedChildren_swapSigns p]
    let F := fun r : MarkedPath => f j.val (p,r)
    let H := fun r : MarkedPath => g j.val (p.swap,r)
    have hF : Measurable F := (hf j.val).comp measurable_prodMk_left
    have hH : Measurable H := (hg j.val).comp measurable_prodMk_left
    change (∫⁻ r,F r ∂Measure.map (assembledHalf (gatherStar p)) (selectedPhysicalChildren p)) =
      ∫⁻ r,H r ∂Measure.map (assembledHalf (gatherStar p.swap))
        (Measure.map (swapStarChildReports p) (selectedPhysicalChildren p))
    rw [lintegral_map hF (assembledHalf_measurable _),lintegral_map hH (assembledHalf_measurable _)]
    let J := fun u : ChildHistoryFamily (gatherStar p.swap) => H (assembledHalf (gatherStar p.swap) u)
    have hmJ : Measurable J := hH.comp (assembledHalf_measurable _)
    change _ = ∫⁻ u,J u ∂Measure.map (swapStarChildReports p) (selectedPhysicalChildren p)
    rw [lintegral_map hmJ (swapStarChildReports_law p).measurable]
    exact lintegral_congr (fun r => hc p r j)
  rw [hE,hswap.lintegral_comp (physTotal_measurable g hg)]


#print axioms armSum_reflect
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
