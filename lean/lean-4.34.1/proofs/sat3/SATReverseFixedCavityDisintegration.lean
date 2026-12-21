module

public import SATReverseCommonForwardBudget
public import SATReverseNormalizedActualTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section

/-! The abstract matched-report expectation is exactly the weighted
mixture of the normalized physical forward cavities. In particular
the inverse first moment read on a positive fibre is its literal
conditional integral, without assuming bounded costs. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport

variable {A J : Type*} [mA : MeasurableSpace A] [mJ : MeasurableSpace J]
variable [MeasurableSingletonClass J]

def reportCavity (μ : Measure A) (r : A→J) (j : J) : Measure A :=
  ProbabilityTheory.cond μ (r ⁻¹' {j})

omit mJ [MeasurableSingletonClass J] in
theorem reportCavity_integrable (μ : Measure A) {r : A→J} {f : A→ℝ}
    (hI : Integrable f μ) (j : J) : Integrable f (reportCavity μ r j) := by
  by_cases h : μ (r ⁻¹' {j})=0
  · simp [reportCavity,ProbabilityTheory.cond,h,Measure.restrict_eq_zero.mpr h]
  · exact hI.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr h)

omit mJ [MeasurableSingletonClass J] in
theorem fixedReportPairAt_cavity (μ : Measure A) [IsFiniteMeasure μ]
    (r : A→J) (j : J) :
    fixedReportPairAt μ r j=
      μ (r ⁻¹' {j}) • (reportCavity μ r j).prod (reportCavity μ r j) := by
  let E := r ⁻¹' ({j}:Set J)
  let M := μ.restrict E
  let p := μ E
  have hU : M univ=p := Measure.restrict_apply_univ _
  change (M univ)⁻¹ • M.prod M=p • (p⁻¹ • M).prod (p⁻¹ • M)
  rw [hU]
  by_cases h : p=0
  · have hM : M=0 := Measure.restrict_eq_zero.mpr h
    simp [hM,h]
  have hT : p≠∞ := measure_ne_top _ _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,smul_smul,
    ENNReal.mul_inv_cancel h hT,one_mul]

omit mA [MeasurableSingletonClass J] in
theorem comap_real_fibre_const (r : A→J) {z : A→ℝ}
    (hz : @Measurable A ℝ (mJ.comap r) _ z) {a b : A} (hab : r a=r b) :
    z a=z b := by
  obtain ⟨U,_,hU⟩ := (hz (measurableSet_singleton (z a)))
  have ha : r a∈U := by
    change a∈r ⁻¹' U
    rw [hU]
    rfl
  rw [hab] at ha
  have hb : b∈z ⁻¹' {z a} := hU ▸ ha
  exact (mem_singleton_iff.mp hb).symm

theorem fixedInvMean_eq_cavity (μ : Measure A) [IsFiniteMeasure μ]
    {r : A→J} (hr : Measurable r) {f : A→ℝ} (hI : Integrable f μ)
    {j : J} (hP : μ (r ⁻¹' {j})≠0) {a : A} (ha : r a=j) :
    fixedInvMean μ f r a=∫ u,f u ∂reportCavity μ r j := by
  let E := r ⁻¹' ({j}:Set J)
  let g := fixedInvMean μ f r
  have hE : MeasurableSet E := (measurableSet_singleton _).preimage hr
  have hEm : @MeasurableSet A (mJ.comap r) E := ⟨{j},measurableSet_singleton _,rfl⟩
  have hG : @Measurable A ℝ (mJ.comap r) _ g :=
    (stronglyMeasurable_condExp (m:=mJ.comap r) (f:=f) (μ:=μ)).measurable
  have hA : ∀ᵐ b ∂μ.restrict E, g b=g a := (ae_restrict_mem hE).mono
    (fun _ hb => comap_real_fibre_const r hG ((mem_singleton_iff.mp hb).trans ha.symm))
  have hC := setIntegral_condExp (μ:=μ) hr.comap_le hI hEm
  change (∫ b in E,g b ∂μ)=∫ b in E,f b ∂μ at hC
  rw [integral_congr_ae hA,integral_const,measureReal_restrict_apply_univ,measureReal_def,smul_eq_mul] at hC
  change g a=∫ u,f u ∂reportCavity μ r j
  rw [reportCavity,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    ← show E=r ⁻¹' {j} from rfl,← hC,← mul_assoc,inv_mul_cancel₀ ((ENNReal.toReal_pos hP (measure_ne_top _ _)).ne'),one_mul]

#print axioms reportCavity_integrable
#print axioms fixedReportPairAt_cavity
#print axioms fixedInvMean_eq_cavity
end Response.SATModel.ReverseReport

