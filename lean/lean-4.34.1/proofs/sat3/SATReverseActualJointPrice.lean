module

public import SATReverseActualJointMarginals
@[expose] public section

/-! The old full shape, *not* the masked distribution, pays for
the joint coupling. The two children are refreshed inside a single
sample. A partition into sibling pairs incurs at most twice the total
one-address price, independently of the hidden window depth k. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory Response.ER Response.SAT
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def jointPhysicalCost (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s)
    (p : ((ShapeLeaves d s→FieldWindow k)×FieldWindow k)×FieldWindow k) : ℝ≥0∞ :=
  ENNReal.ofReal (bernRootSq (windowField (k+d) (cutWindow k d s p.1.1)).val
    (windowField (k+d) (cutWindow k d s (replaceBoth i j p))).val)

private theorem jointCost_measurable {I X : Type} [MeasurableSpace X]
    {g : (I→X)→ℝ} (hg : Measurable g) (i j : I) :
    Measurable (fun p : ((I→X)×X)×X => ENNReal.ofReal
      (bernRootSq (g p.1.1) (g (replaceBoth i j p)))) := by
  have hU (l : I) : Measurable (fun p : (I→X)×X => Function.update p.1 l p.2) := measurable_update'
  have hV : Measurable (replaceBoth (X:=X) i j) :=
    (hU j).comp (((hU i).comp measurable_fst).prodMk measurable_snd)
  unfold bernRootSq
  fun_prop

theorem jointPhysicalCost_measurable (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s) :
    Measurable (jointPhysicalCost k d s i j) :=
  jointCost_measurable (measurable_subtypeVal.comp
    ((windowField_meas (k+d)).comp (cutWindow_measurable k d s))) i j

def jointOldPrice (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s) : ℝ≥0∞ :=
  ∑' lab : ShapeLeaves d s→BareShape k,
    (bareWindowLaw (k+d)).toMeasure
      (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) *
      ∫⁻ p,jointPhysicalCost k d s i j p ∂physicalJointSource k d s lab i

theorem joint_price_before_collapse (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s) :
    jointOldPrice k d s i j =
      actualShapeMass d s * ∫⁻ p,jointPhysicalCost k d s i j p
        ∂(((cutFrontier k d s).prod (bareWindowLaw k).toMeasure).prod (bareWindowLaw k).toMeasure) := by
  unfold jointOldPrice physicalJointSource
  simp_rw [lintegral_prod _ (jointPhysicalCost_measurable k d s i j).aemeasurable]
  exact actual_refresh_average_full k d s i _

private theorem collapse_update (k : ℕ) {I : Type} (z : I→FieldWindow k) (i : I)
    (w : FieldWindow k) :
    (fun l => windowField k (Function.update z i w l)) =
      Function.update (fun l => windowField k (z l)) i (windowField k w) := by
  funext l
  by_cases h : l=i
  · subst l; simp
  · simp [h]

theorem joint_refresh_paid_to_scalar (k d : ℕ) (s : BareShape d) (i j : ShapeLeaves d s) :
    jointOldPrice k d s i j = actualShapeMass d s *
      doubleLeafFee Boundary.prior.toMeasure
        (fun x => (windowField d (fixedWindow d s x)).val) i j := by
  rw [joint_price_before_collapse]
  let F := fun x => (windowField d (fixedWindow d s x)).val
  let G := fun p : ((ShapeLeaves d s→UnitInterval)×UnitInterval)×UnitInterval =>
    ENNReal.ofReal (bernRootSq (F p.1.1) (F (replaceBoth i j p)))
  have hF : Measurable F := measurable_subtypeVal.comp
    ((windowField_meas d).comp (fixedWindow_measurable d s))
  have hG : Measurable G := jointCost_measurable hF i j
  have h1 : MeasurePreserving (windowField k) (bareWindowLaw k).toMeasure Boundary.prior.toMeasure :=
    ⟨windowField_meas k,actual_windowField_prior k⟩
  have hS := ((frontierScalars_prior k d s).prod h1).prod h1
  congr 1
  refine Eq.trans ?_ (hS.lintegral_comp hG)
  apply lintegral_congr
  intro p
  simp only [jointPhysicalCost,replaceBoth,cutWindow_rootField,collapse_update]
  rfl

theorem joint_physical_partition_bound {J : Type} [Fintype J] (k d : ℕ) (s : BareShape d)
    (e : J × Bool ≃ ShapeLeaves d s) :
    (∑ a : J, jointOldPrice k d s (e (a,false)) (e (a,true))) ≤
      actualShapeMass d s * (2 * ∑ l : ShapeLeaves d s, singleLeafFee Boundary.prior.toMeasure
        (fun x => (windowField d (fixedWindow d s x)).val) l) := by
  simp_rw [joint_refresh_paid_to_scalar]
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (doubleLeafFee_partition_bound Boundary.prior.toMeasure e
    (measurable_subtypeVal.comp ((windowField_meas d).comp (fixedWindow_measurable d s))))

#print axioms joint_refresh_paid_to_scalar
#print axioms joint_physical_partition_bound
end Response.SATModel.ReverseReport
