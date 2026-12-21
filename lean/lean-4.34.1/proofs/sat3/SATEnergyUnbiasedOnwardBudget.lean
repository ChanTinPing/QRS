module

public import SATEnergyCountedPoisson
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section

/-!
The unbiased socket marginal controls the aggregate next-step error
on actual non-backtracking directed paths, not just at an independent
cavity draw. The extra incoming mark changes the word weight from degree
to degree times degree minus one. A quadratic degree tail is enough.
-/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Set Finset Filter
namespace Response.SATModel.EnergyBridge
variable {X : Type} [MeasurableSpace X]

def fullWordSocketKernel (w : CountedReport X) : Measure X :=
  Measure.sum (fun j : Fin w.1 => Measure.dirac (w.2 j))

theorem fullWordSocketKernel_measurable : Measurable (fullWordSocketKernel (X:=X)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  apply measurable_of_sigma_components
  intro k
  simp only [fullWordSocketKernel,Measure.sum_apply _ hS,tsum_fintype,Measure.dirac_apply' _ hS]
  exact Finset.measurable_sum _ (fun j _ => measurable_const.indicator (hS.preimage (measurable_pi_apply j)))

def fullWordSocketLaw (ν : Measure (CountedReport X)) : Measure X :=
  ν.bind fullWordSocketKernel

def wordErrors (f : X→ℝ≥0∞) (w : CountedReport X) : ℝ≥0∞ :=
  ∑ i : Fin w.1,f (w.2 i)

theorem wordErrors_measurable {f : X→ℝ≥0∞} (hf : Measurable f) : Measurable (wordErrors f) := by
  apply measurable_of_sigma_components
  intro k
  change Measurable (fun a : Fin k→X => ∑ j : Fin k,f (a j))
  exact Finset.measurable_sum _ (fun j _ => (hf.comp (measurable_pi_apply j) :
    Measurable (fun a : Fin k→X => f (a j))))

theorem fullWordSocketLaw_read (ν : Measure (CountedReport X)) {f : X→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x,f x ∂fullWordSocketLaw ν) = ∫⁻ w,wordErrors f w ∂ν := by
  unfold fullWordSocketLaw
  rw [Measure.lintegral_bind fullWordSocketKernel_measurable.aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro w
  simp only [fullWordSocketKernel,lintegral_sum_measure,lintegral_dirac' _ hf,tsum_fintype,wordErrors]

def onwardErrors (f : X→ℝ≥0∞) (w : CountedReport X) : ℝ≥0∞ :=
  ∑ i : Fin w.1,∑ j ∈ (Finset.univ : Finset (Fin w.1)).erase i,f (w.2 j)

omit [MeasurableSpace X] in
theorem onwardErrors_eq (f : X→ℝ≥0∞) (w : CountedReport X) :
    onwardErrors f w = (↑(w.1-1:ℕ):ℝ≥0∞)*wordErrors f w := by
  unfold onwardErrors wordErrors
  simp_rw [← Finset.filter_ne, Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter,Finset.filter_ne']
  simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def onwardTail (ν : Measure (CountedReport X)) (D : ℕ) : ℝ≥0∞ :=
  ∫⁻ w in {w : CountedReport X | D<w.1},(w.1:ℝ≥0∞)^2 ∂ν

private theorem highAritySet_meas (D : ℕ) :
    MeasurableSet {w : CountedReport X | D<w.1} := by
  have hm : Measurable (fun w : CountedReport X => w.1) :=
    measurable_of_sigma_components (fun _ => measurable_const)
  change MeasurableSet ((fun w : CountedReport X => w.1) ⁻¹' {k : ℕ | D<k})
  exact hm ((Set.to_countable {k : ℕ | D<k}).measurableSet)

theorem onward_integral_bound (ν : Measure (CountedReport X)) (D : ℕ)
    {f : X→ℝ≥0∞} (hf : Measurable f) (hu : ∀ x,f x≤1) :
    (∫⁻ w,onwardErrors f w ∂ν) ≤ (D:ℝ≥0∞)*(∫⁻ x,f x ∂fullWordSocketLaw ν)+onwardTail ν D := by
  let A := {w : CountedReport X | D<w.1}
  have hA : MeasurableSet A := highAritySet_meas D
  rw [fullWordSocketLaw_read ν hf,← lintegral_const_mul _ (wordErrors_measurable hf)]
  unfold onwardTail
  have hm : Measurable (fun w : CountedReport X => (D:ℝ≥0∞)*wordErrors f w) :=
    measurable_const.mul (wordErrors_measurable hf)
  rw [← lintegral_indicator hA,← lintegral_add_left hm]
  apply lintegral_mono
  intro w
  rw [onwardErrors_eq]
  by_cases hw : w.1≤D
  · exact (mul_le_mul' (by exact_mod_cast (Nat.sub_le w.1 1).trans hw) le_rfl).trans (le_add_right le_rfl)
  · have hu' : wordErrors f w ≤ (w.1:ℝ≥0∞) := by
      unfold wordErrors
      calc
        _ ≤ ∑ _ : Fin w.1,(1:ℝ≥0∞) := Finset.sum_le_sum (fun i _ => hu (w.2 i))
        _ = _ := by simp [nsmul_eq_mul]
    have hh : (↑(w.1-1:ℕ):ℝ≥0∞)*wordErrors f w ≤ (w.1:ℝ≥0∞)^2 := by
      rw [pow_two]
      exact mul_le_mul' (by exact_mod_cast Nat.sub_le w.1 1) hu'
    exact hh.trans (by
      change _ ≤ (D:ℝ≥0∞)*wordErrors f w + A.indicator (fun v => (v.1:ℝ≥0∞)^2) w
      rw [Set.indicator_of_mem (show w∈A from lt_of_not_ge hw)]
      exact le_add_left le_rfl)

theorem onwardTail_tendsto (ν : Measure (CountedReport X))
    (h : ∫⁻ w : CountedReport X,(w.1:ℝ≥0∞)^2 ∂ν ≠ ∞) :
    Tendsto (onwardTail ν) atTop (𝓝 0) := by
  let f := fun w : CountedReport X => (w.1:ℝ≥0∞)^2
  let M := ν.withDensity f
  let T := fun D : ℕ => {w : CountedReport X | D<w.1}
  have hT (D : ℕ) : MeasurableSet (T D) := highAritySet_meas D
  have hI : ∀ D, M (T D)=onwardTail ν D := fun D => withDensity_apply f (hT D)
  have hA : Antitone T := fun _ _ h _ w => h.trans_lt w
  have hf : M (T 0) ≠ ∞ := by
    have hB : IsFiniteMeasure M := isFiniteMeasure_withDensity h
    exact measure_ne_top M _
  have hE : (⋂ D,T D)=∅ := by
    ext w
    simp only [Set.mem_iInter,Set.mem_empty_iff_false]
    exact iff_false_intro (fun h => lt_irrefl w.1 (h w.1))
  have hLim := tendsto_measure_iInter_atTop (μ:=M) (fun D => (hT D).nullMeasurableSet) hA ⟨0,hf⟩
  rw [hE,measure_empty] at hLim
  exact hLim.congr hI

theorem onward_integral_tendsto (ν : Measure (CountedReport X))
    (h : ∫⁻ w : CountedReport X,(w.1:ℝ≥0∞)^2 ∂ν ≠ ∞)
    (f : ℕ→X→ℝ≥0∞) (hf : ∀ n,Measurable (f n)) (hu : ∀ n x,f n x≤1)
    (he : Tendsto (fun n => ∫⁻ x,f n x ∂fullWordSocketLaw ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ w,onwardErrors (f n) w ∂ν) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hhalf : 0<ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨D,hD⟩ := ((ENNReal.tendsto_nhds_zero.mp (onwardTail_tendsto ν h)) _ hhalf).exists
  have ht : Tendsto (fun n => (D:ℝ≥0∞)*(∫⁻ x,f n x ∂fullWordSocketLaw ν)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (ENNReal.Tendsto.const_mul he (Or.inr (by simp : (D:ℝ≥0∞)≠∞)))
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht _ hhalf] with n hn
  exact (onward_integral_bound ν D (hf n) (hu n)).trans
    ((add_le_add hn hD).trans (by simp [ENNReal.add_halves]))

#print axioms onwardErrors_eq
#print axioms fullWordSocketLaw_read
#print axioms onward_integral_tendsto
end Response.SATModel.EnergyBridge
