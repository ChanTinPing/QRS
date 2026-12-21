module

public import TerminalDegreeFiniteMeasureSeries
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
@[expose] public section

/-! A measurable envelope for each word suffices for Markov on the
actual visit budget, even if the winning witness was chosen using
the complete private adaptive tape. -/
namespace JSP960.TerminalDegreeAdaptive
open MeasureTheory Finset Set
open scoped ENNReal
noncomputable section
variable {Ω I : Type*} [MeasurableSpace Ω]

theorem degree_continuous_count_markov
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset I) (event : I→Set Ω)
    (hM : ∀ i∈S,MeasurableSet (event i))
    (A : Set Ω) (C : ℕ) (hC : 0<C)
    (h : ∀ z∈A,C≤(@Finset.filter _ (fun i=>z∈event i) (Classical.decPred _) S).card) :
    (μ A).toReal≤(∑ i∈S,(μ (event i)).toReal)/(C:ℝ) := by
  classical
  let f (i : I) := (event i).indicator (fun _ : Ω=>(1:ℝ≥0∞))
  have hMeas (i iS) : Measurable (f i) := measurable_const.indicator (hM i iS)
  have hSumM : Measurable (fun z=>∑ i∈S,f i z) := Finset.measurable_sum S hMeas
  have hRelation (z : Ω) : ∑ i∈S,f i z=((S.filter (fun i=>z∈event i)).card:ℝ≥0∞) := by
    have h₁ : (∑ _∈S.filter (fun i=>z∈event i),(1:ℝ≥0∞))=
        ((S.filter (fun i=>z∈event i)).card:ℝ≥0∞) := by simp
    rw [←h₁,Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    simp [f,Set.indicator_apply]
  have hSub : A⊆{z | (C:ℝ≥0∞)≤∑ i∈S,f i z} := by
    intro z hz
    change (C:ℝ≥0∞)≤_
    rw [hRelation]
    exact_mod_cast h z hz
  have hInt : (∫⁻ z,∑ i∈S,f i z ∂μ)=∑ i∈S,μ (event i) := by
    rw [lintegral_finset_sum S hMeas]
    apply sum_congr rfl
    intro i hi
    simp [f,lintegral_indicator (hM i hi)]
  have hh := (mul_le_mul_left' (measure_mono (μ:=μ) hSub) (C:ℝ≥0∞)).trans
    (mul_meas_ge_le_lintegral (μ:=μ) hSumM (C:ℝ≥0∞))
  rw [hInt] at hh
  have ht : (∑ i∈S,μ (event i))≠⊤ := ENNReal.sum_ne_top.mpr (fun i _=>measure_ne_top _ _)
  have hr := ENNReal.toReal_mono ht hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_sum (fun i _=>measure_ne_top _ _)] at hr
  exact (le_div_iff₀ (by exact_mod_cast hC : 0<(C:ℝ))).mpr (by simpa only [mul_comm] using hr)

#print axioms degree_continuous_count_markov
end
end JSP960.TerminalDegreeAdaptive
