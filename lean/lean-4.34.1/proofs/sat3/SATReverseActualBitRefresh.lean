module

public import SATReverseActualEdgeBits
public import SATReverseContinuousForward
public import SATReverseTiltCoupling
@[expose] public section

/-! Push the bare conditional measure through a sampled record BEFORE
the reverse bit is chosen. Change the density separately on each side:
the two selected laws are not asserted to be independent. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport

variable {T U : Type*} [MeasurableSpace T] [MeasurableSpace U]

def reverseBitMean (μ : Measure T) (y : T→ℝ) (b : Bool) : ℝ :=
  ∫ t,bitMass (y t) b ∂μ

def reverseBitLikelihood (μ : Measure T) (y : T→ℝ) (b : Bool) : InteriorField→ℝ :=
  meanCompatCavity (positiveTilt (μ:=μ)
    (fun t=>bitMass (y t) b/reverseBitMean μ y b)) y

theorem reverseBit_measurable {y : T→ℝ} (hy : Measurable y) (b : Bool) :
    Measurable (fun t=>bitMass (y t) b) := by
  cases b
  · exact measurable_const.sub hy
  · exact hy

theorem reverseBitMean_nonneg (μ : Measure T) {y : T→ℝ}
    (hY : ∀ t,y t∈Icc 0 1) (b : Bool) : 0≤reverseBitMean μ y b :=
  integral_nonneg (fun t=>(bitMass_mem (hY t) b).1)

theorem reverseBitMean_pos_mono {μ ν : Measure T} [IsFiniteMeasure ν] (h : μ ≪ ν)
    {y : T→ℝ} (hy : Measurable y) (hY : ∀ t,y t∈Icc 0 1)
    (b : Bool) (hu : 0<reverseBitMean μ y b) : 0<reverseBitMean ν y b := by
  refine lt_of_le_of_ne (reverseBitMean_nonneg ν hY b) ?_
  intro hz
  have hi : Integrable (fun t=>bitMass (y t) b) ν :=
    (integrable_const (1:ℝ)).mono' (reverseBit_measurable hy b).aestronglyMeasurable
      (.of_forall fun t=>by
        rw [Real.norm_of_nonneg (bitMass_mem (hY t) b).1]
        exact (bitMass_mem (hY t) b).2)
  have h0 := (integral_eq_zero_iff_of_nonneg (fun t=>(bitMass_mem (hY t) b).1) hi).mp hz.symm
  apply hu.ne'
  exact (integral_congr_ae (h.ae_le h0)).trans (integral_zero T ℝ)

theorem reverseBitMean_comp {μ : Measure T} {ν : Measure U} {g : T→U}
    (h : MeasurePreserving g μ ν) {y : U→ℝ} (hy : Measurable y) (b : Bool) :
    reverseBitMean μ (y ∘ g) b=reverseBitMean ν y b := by
  unfold reverseBitMean
  rw [← h.map_eq,integral_map h.measurable.aemeasurable
    (reverseBit_measurable hy b).aestronglyMeasurable]
  rfl

theorem reverseBitLikelihood_comp {μ : Measure T} {ν : Measure U} {g : T→U}
    (h : MeasurePreserving g μ ν) {y : U→ℝ} (hy : Measurable y)
    (hY : ∀ t,y t∈Icc 0 1) (b : Bool) :
    reverseBitLikelihood μ (y ∘ g) b=reverseBitLikelihood ν y b := by
  funext x
  unfold reverseBitLikelihood meanCompatCavity meanCompatInt
  rw [reverseBitMean_comp h hy b]
  have hM : Measurable (fun u=>bitMass (y u) b/reverseBitMean ν y b) :=
    (reverseBit_measurable hy b).div_const _
  have h0 (u : U) : 0≤bitMass (y u) b/reverseBitMean ν y b :=
    div_nonneg (bitMass_mem (hY u) b).1 (reverseBitMean_nonneg ν hY b)
  have hT : Measurable (fun t=>bitMass ((y ∘ g) t) b/reverseBitMean ν y b) :=
    hM.comp h.measurable
  rw [positiveTilt_integral hT (fun t=>h0 (g t)),
    positiveTilt_integral hM h0]
  have hI := integral_map (μ:=μ) h.measurable.aemeasurable
    (hM.mul ((measurable_const.sub (measurable_const.mul hy)).inv :
      Measurable (fun t=>(1-x.val*y t)⁻¹))).aestronglyMeasurable
  rw [h.map_eq] at hI
  exact hI.symm

#print axioms reverseBitMean_pos_mono
#print axioms reverseBitLikelihood_comp
end Response.SATModel.ReverseReport
