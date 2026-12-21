module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section

/-! A common-mass coupling with arbitrary finite residual laws. The
known shared submeasure stays on the original coupled record; the
two residual draws may be taken independent. -/
noncomputable section
open scoped ENNReal
open MeasureTheory Set Filter
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

def sharedMassCoupling (m l r : Measure A) : Measure (A × A) :=
  Measure.map (fun z => (z,z)) m + (l univ)⁻¹ • (l.prod r)

theorem sharedMassCoupling_fst (m l r : Measure A)
    [IsFiniteMeasure l] [IsFiniteMeasure r] (h : l univ=r univ) :
    Measure.map Prod.fst (sharedMassCoupling m l r) = m+l := by
  unfold sharedMassCoupling
  have hd : Measurable (fun z : A => (z,z)) := measurable_id.prodMk measurable_id
  rw [Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst hd,Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_fst_prod,← h]
  change Measure.map id m+(l univ)⁻¹ • (l univ • l)=_
  rw [Measure.map_id,smul_smul]
  by_cases h0 : l univ=0
  · have hl : l=0 := Measure.measure_univ_eq_zero.mp h0
    simp [hl]
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _),one_smul]

theorem sharedMassCoupling_snd (m l r : Measure A)
    [IsFiniteMeasure l] [IsFiniteMeasure r] (h : l univ=r univ) :
    Measure.map Prod.snd (sharedMassCoupling m l r) = m+r := by
  unfold sharedMassCoupling
  have hd : Measurable (fun z : A => (z,z)) := measurable_id.prodMk measurable_id
  rw [Measure.map_add _ _ measurable_snd,Measure.map_map measurable_snd hd,Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_snd_prod]
  change Measure.map id m+(l univ)⁻¹ • (l univ • r)=_
  rw [Measure.map_id,smul_smul]
  by_cases h0 : l univ=0
  · have hr : r=0 := Measure.measure_univ_eq_zero.mp (h.symm.trans h0)
    simp [hr]
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _),one_smul]

theorem sharedMassCoupling_residual_mass (l r : Measure A)
    [IsFiniteMeasure l] [IsFiniteMeasure r] (h : l univ=r univ) :
    ((l univ)⁻¹ • (l.prod r)) univ = l univ := by
  have hprod : (l.prod r) univ=l univ*r univ := by
    simp only [Measure.prod_apply MeasurableSet.univ,preimage_univ,lintegral_const,mul_comm]
  rw [_root_.smul_apply,hprod,← h,smul_eq_mul,← mul_assoc]
  by_cases h0 : l univ=0
  · simp [h0]
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _),one_mul]

theorem sharedMassCoupling_probability (m l r : Measure A)
    [IsFiniteMeasure l] [IsFiniteMeasure r] (h : l univ=r univ)
    [IsProbabilityMeasure (m+l)] : IsProbabilityMeasure (sharedMassCoupling m l r) := by
  refine ⟨?_⟩
  have hh := congrArg (fun u : Measure A => u univ) (sharedMassCoupling_fst m l r h)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hh
  exact hh.trans measure_univ

theorem sharedMassCoupling_displacement (m l r : Measure A)
    [IsFiniteMeasure m] [IsFiniteMeasure l] [IsFiniteMeasure r] (h : l univ=r univ)
    {y z : A → ℝ} (hy : Measurable y) (hz : Measurable z)
    (hY : ∀ a,y a∈Icc 0 1) (hZ : ∀ a,z a∈Icc 0 1) :
    (∫ p,|y p.1-z p.2| ∂sharedMassCoupling m l r) ≤
      (∫ p,|y p-z p| ∂m)+(l univ).toReal := by
  let diag := Measure.map (fun u : A => (u,u)) m
  let rest := (l univ)⁻¹ • (l.prod r)
  let g : A × A → ℝ := fun p => |y p.1-z p.2|
  have hg : Measurable g := continuous_abs.measurable.comp ((hy.comp measurable_fst).sub (hz.comp measurable_snd))
  have hlim : ∀ p,g p≤1 := by
    intro p
    exact abs_le.mpr ⟨by linarith only [(hY p.1).1,(hZ p.2).2], by linarith only [(hY p.1).2,(hZ p.2).1]⟩
  have hM : rest univ=l univ := sharedMassCoupling_residual_mass l r h
  let _ : IsFiniteMeasure rest := ⟨hM ▸ measure_lt_top l univ⟩
  have hi (ν : Measure (A × A)) [IsFiniteMeasure ν] : Integrable g ν := by
    refine (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simpa [g,Real.norm_eq_abs] using hlim p
  change (∫ p,g p ∂(diag+rest))≤_
  rw [integral_add_measure (hi diag) (hi rest)]
  have hd : (∫ p,g p ∂diag)=(∫ p,|y p-z p| ∂m) := by
    unfold diag
    exact integral_map (measurable_id.prodMk measurable_id).aemeasurable hg.aestronglyMeasurable
  rw [hd]
  have hr := integral_mono (hi rest) (integrable_const (1:ℝ)) hlim
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,hM] at hr
  exact add_le_add le_rfl hr

#print axioms sharedMassCoupling_fst
#print axioms sharedMassCoupling_snd
#print axioms sharedMassCoupling_displacement
end Response.SATModel.ReverseReport

