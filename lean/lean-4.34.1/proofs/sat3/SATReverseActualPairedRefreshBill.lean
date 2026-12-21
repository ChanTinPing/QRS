module

public import SATReverseActualRefreshAverage
public import SATReverseDoubleRefresh
@[expose] public section

/-! The exact original-conditioning KL coupling term reduces to the
already proved scalar one-descendant bill for paired bare layers.
The replacement is applied before the scalar collapse; changing a full
physical descendant is not being identified with a report resample. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory Response.ER Response.SAT
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem frontierScalars_prior (k d : ℕ) (s : BareShape d) :
    MeasurePreserving (fun (x : ShapeLeaves d s→FieldWindow k) i => windowField k (x i))
      (cutFrontier k d s) (fixedFrontier d s) := by
  refine ⟨Measurable.of_eval (fun i=>(windowField_meas k).comp (measurable_pi_apply i)),?_⟩
  unfold cutFrontier fixedFrontier
  rw [Measure.pi_map_pi (fun _=>(windowField_meas k).aemeasurable)]
  simp_rw [actual_windowField_prior]

def exactPhysicalPairCost (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s)
    (p : (ShapeLeaves d s→FieldWindow k)×FieldWindow k) : ℝ≥0∞ :=
  ENNReal.ofReal (bernRootSq (windowField (k+d) (cutWindow k d s p.1)).val
    (windowField (k+d) (cutWindow k d s (Function.update p.1 i p.2))).val)

theorem refresh_scalar_pointwise (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s)
    (p : (ShapeLeaves d s→FieldWindow k)×FieldWindow k) :
    exactPhysicalPairCost k d s i p = ENNReal.ofReal
      (bernRootSq (windowField d (fixedWindow d s (fun j=>windowField k (p.1 j)))).val
        (windowField d (fixedWindow d s (Function.update
          (fun j=>windowField k (p.1 j)) i (windowField k p.2)))).val) := by
  have h : (fun j=>windowField k (Function.update p.1 i p.2 j)) =
      Function.update (fun j=>windowField k (p.1 j)) i (windowField k p.2) := by
    funext j
    by_cases hj : j=i
    · subst j; simp
    · simp [hj]
  simp only [exactPhysicalPairCost,cutWindow_rootField,h]

theorem refresh_paid_to_scalar (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s) :
    (∑' lab : ShapeLeaves d s→BareShape k,
      (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) *
        ∫⁻ p,exactPhysicalPairCost k d s i p ∂physicalWindowRefreshSource k d s lab i) =
    actualShapeMass d s * singleLeafFee Response.SATModel.Boundary.prior.toMeasure
        (fun x => (windowField d (fixedWindow d s x)).val) i := by
  rw [actual_refresh_average_full]
  let F := fun x => (windowField d (fixedWindow d s x)).val
  let G : (ShapeLeaves d s→UnitInterval)×UnitInterval→ℝ≥0∞ :=
    fun p => ENNReal.ofReal (bernRootSq (F p.1) (F (Function.update p.1 i p.2)))
  have hF : Measurable F := measurable_subtypeVal.comp
    ((windowField_meas d).comp (fixedWindow_measurable d s))
  have hG : Measurable G := by
    have hu : Measurable (fun p : (ShapeLeaves d s→UnitInterval)×UnitInterval =>
      Function.update p.1 i p.2) := measurable_update'
    have h1 := hF.comp (measurable_fst : Measurable
      (Prod.fst : (ShapeLeaves d s→UnitInterval)×UnitInterval→(ShapeLeaves d s→UnitInterval)))
    have h2 := hF.comp hu
    unfold G bernRootSq
    fun_prop
  have hS := (frontierScalars_prior k d s).prod ⟨windowField_meas k,actual_windowField_prior k⟩
  congr 1
  exact (lintegral_congr (refresh_scalar_pointwise k d s i)).trans (hS.lintegral_comp hG)

#print axioms refresh_paid_to_scalar
end Response.SATModel.ReverseReport
