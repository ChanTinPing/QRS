module

public import SATReverseActualWindowRefresh
public import SATReverseActualWindowCollapse
@[expose] public section

/-! Sum the *old* literal shape conditions with their original masses.
The selected coupling becomes exactly the unrestricted one-coordinate
replacement; no extra retained mass is charged for the masked law. -/
noncomputable section
open scoped Classical ENNReal BigOperators ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem measure_smul_cond_countable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] (M : Measure X) [IsFiniteMeasure M]
    {read : X→Y} (hm : Measurable read) :
    Measure.sum (fun y : Y => M (read ⁻¹' {y}) • ProbabilityTheory.cond M (read ⁻¹' {y})) = M := by
  have hCell (y : Y) :
      M (read ⁻¹' {y}) • ProbabilityTheory.cond M (read ⁻¹' {y}) =
        M.restrict (read ⁻¹' {y}) := by
    by_cases h : M (read ⁻¹' {y})=0
    · rw [h,zero_smul,Measure.restrict_eq_zero.mpr h]
    · rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]
  simp_rw [hCell]
  rw [← Measure.restrict_iUnion]
  · rw [show (⋃ y : Y,read ⁻¹' {y})=univ by ext x; simp]
    exact Measure.restrict_univ
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hab ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy))
  · intro z
    exact (measurableSet_singleton z).preimage hm

theorem old_shape_mass_uses_cut (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) :
    (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) =
      actualShapeMass d s * (cutFrontier k d s)
        (Set.univ.pi (fun j=> reportFibre (readBareShape k) (lab j))) := by
  let R := reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)
  have hR := reportFibre_measurable (readBareShape_measurable (k+d)) (cutBareShape k d s lab)
  have hsub : R ⊆ reportFibre (readWindowPrefix k d) s :=
    (fullShape_sub_masked k d s lab i).trans (physicalMaskedShapeCell_sub_prefix k d s lab i)
  have h := congrArg (fun M : Measure (FieldWindow (k+d))=>M R) (physical_bare_window_restriction k d s)
  rw [Measure.restrict_apply hR,Set.inter_eq_left.mpr hsub,_root_.smul_apply,smul_eq_mul,
    actualCutMass_independent] at h
  change _ = actualShapeMass d s * ((cutFrontier k d s).map (cutWindow k d s)) R at h
  rw [Measure.map_apply (cutWindow_measurable k d s) hR,cutWindow_oldShape_cell] at h
  exact h

theorem actual_refresh_average_full (k d : ℕ) (s : BareShape d) (i : ShapeLeaves d s)
    (f : ((ShapeLeaves d s→FieldWindow k)×FieldWindow k)→ℝ≥0∞) :
    (∑' lab : ShapeLeaves d s→BareShape k,
      (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) *
        ∫⁻ p,f p ∂physicalWindowRefreshSource k d s lab i) =
    actualShapeMass d s * ∫⁻ p,f p ∂(cutFrontier k d s).prod (bareWindowLaw k).toMeasure := by
  let M := (cutFrontier k d s).prod (bareWindowLaw k).toMeasure
  let label : ((ShapeLeaves d s→FieldWindow k)×FieldWindow k)→(ShapeLeaves d s→BareShape k) :=
    fun p j => readBareShape k (p.1 j)
  have hLabel : Measurable label := Measurable.of_eval (fun j =>
    (readBareShape_measurable k).comp ((measurable_pi_apply j).comp measurable_fst))
  have hlabel (lab : ShapeLeaves d s→BareShape k) :
      label ⁻¹' {lab} = (Set.univ.pi (fun j=> reportFibre (readBareShape k) (lab j))) ×ˢ
        (Set.univ : Set (FieldWindow k)) := by
    ext p
    simp [label,reportFibre,funext_iff]
  have hOut (lab : ShapeLeaves d s→BareShape k) :
      frontierOutside k d lab i ∩ ((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹'
        reportFibre (readBareShape k) (lab i)) =
          Set.univ.pi (fun j=> reportFibre (readBareShape k) (lab j)) :=
    (frontierOutside_with_last k d lab i).trans (cutWindow_oldShape_cell k d s lab)
  have hCond (lab : ShapeLeaves d s→BareShape k) :
      physicalWindowRefreshSource k d s lab i = ProbabilityTheory.cond M (label ⁻¹' {lab}) := by
    rw [hlabel]
    change ProbabilityTheory.cond M ((frontierOutside k d lab i ∩
      ((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹' reportFibre (readBareShape k) (lab i)))
        ×ˢ (Set.univ : Set (FieldWindow k))) = _
    rw [hOut]
  have hMass (lab : ShapeLeaves d s→BareShape k) :
      (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) =
      actualShapeMass d s * M (label ⁻¹' {lab}) := by
    rw [hlabel,old_shape_mass_uses_cut k d s lab i]
    simp [M]
  simp_rw [hCond,hMass,mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  change _ = ∫⁻ p,f p ∂M
  conv_rhs => rw [← measure_smul_cond_countable M hLabel,lintegral_sum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul]

#print axioms actual_refresh_average_full
end Response.SATModel.ReverseReport
