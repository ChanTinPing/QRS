module

public import SATEnergyBareShapeRead
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section

/-! The actual high-degree cutoff of ONE-CHANNEL §5: keep short
variable words, and replace each long variable word by its genuine
one-port words. The public type measure changes, but the *unnormalized*
socket marginal is preserved exactly, including signs if they are in
the port alphabet. -/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Set Finset Filter
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

def singletonPortWord (x : X) : CountedReport X := ⟨1,fun _ => x⟩

def wordSocketKernel (w : CountedReport X) : Measure X :=
  Measure.sum (fun i : Fin w.1 => Measure.dirac (w.2 i))

def splitLargeWord (D : ℕ) (w : CountedReport X) : Measure (CountedReport X) :=
  if w.1 ≤ D then Measure.dirac w else
    Measure.sum (fun i : Fin w.1 => Measure.dirac (singletonPortWord (w.2 i)))

theorem wordSocketKernel_measurable : Measurable (wordSocketKernel (X:=X)) := by
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  exact measurable_of_countable _

theorem splitLargeWord_measurable (D : ℕ) : Measurable (splitLargeWord (X:=X) D) := by
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  exact measurable_of_countable _

def wordSocketLaw (ν : Measure (CountedReport X)) : Measure X := ν.bind wordSocketKernel

def splitLargeWordLaw (ν : Measure (CountedReport X)) (D : ℕ) : Measure (CountedReport X) :=
  ν.bind (splitLargeWord D)

omit [Countable X] in
theorem singletonPortWord_socket (x : X) : wordSocketKernel (singletonPortWord x)=Measure.dirac x := by
  ext s hs
  unfold wordSocketKernel singletonPortWord
  rw [Measure.sum_apply _ hs]
  simp

theorem splitLargeWord_socket (D : ℕ) (w : CountedReport X) :
    (splitLargeWord D w).bind wordSocketKernel=wordSocketKernel w := by
  unfold splitLargeWord
  by_cases h : w.1≤D
  · rw [ite_eq_left h,Measure.dirac_bind wordSocketKernel_measurable]
  · rw [ite_eq_right h,Measure.bind_sum _ _ wordSocketKernel_measurable.aemeasurable]
    simp_rw [Measure.dirac_bind wordSocketKernel_measurable,singletonPortWord_socket]
    rfl

theorem splitLargeWordLaw_preserves_sockets (ν : Measure (CountedReport X)) (D : ℕ) :
    wordSocketLaw (splitLargeWordLaw ν D)=wordSocketLaw ν := by
  unfold wordSocketLaw splitLargeWordLaw
  rw [Measure.bind_bind (splitLargeWord_measurable D).aemeasurable wordSocketKernel_measurable.aemeasurable]
  congr 1
  exact funext (splitLargeWord_socket D)

omit [Countable X] [MeasurableSingletonClass X] in
theorem splitLargeWord_count (D : ℕ) (w : CountedReport X) :
    splitLargeWord D w Set.univ = if w.1≤D then 1 else (w.1:ℝ≥0∞) := by
  unfold splitLargeWord
  split
  · simp
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp [tsum_fintype]

def largeWordSocketBudget (ν : Measure (CountedReport X)) (D : ℕ) : ℝ≥0∞ :=
  ∫⁻ w in {w : CountedReport X | D < w.1},(w.1:ℝ≥0∞) ∂ν

theorem splitLargeWordLaw_count_le (ν : Measure (CountedReport X)) (D : ℕ) :
    splitLargeWordLaw ν D Set.univ ≤ ν Set.univ+largeWordSocketBudget ν D := by
  let A := {w : CountedReport X | D < w.1}
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  have hA : MeasurableSet A := Set.to_countable A |>.measurableSet
  unfold splitLargeWordLaw largeWordSocketBudget
  rw [Measure.bind_apply MeasurableSet.univ (splitLargeWord_measurable D).aemeasurable,
    ← lintegral_indicator (μ:=ν) hA,← lintegral_one,← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro w
  change splitLargeWord D w Set.univ ≤ 1 + A.indicator (fun w => (w.1:ℝ≥0∞)) w
  rw [splitLargeWord_count]
  by_cases hw : w.1≤D
  · rw [ite_eq_left hw,Set.indicator_of_notMem (show w∉A from not_lt.mpr hw)]
    simp
  · rw [ite_eq_right hw,Set.indicator_of_mem (show w∈A from lt_of_not_ge hw)]
    exact le_add_left (le_refl _)

theorem largeWordSocketBudget_tendsto (ν : Measure (CountedReport X))
    (h : ∫⁻ w : CountedReport X,(w.1:ℝ≥0∞) ∂ν ≠ ∞) :
    Tendsto (largeWordSocketBudget ν) atTop (𝓝 0) := by
  let _ : MeasurableSingletonClass (CountedReport X) := countedReport_singleton
  let f := fun w : CountedReport X => (w.1:ℝ≥0∞)
  let M := ν.withDensity f
  let T := fun D : ℕ => {w : CountedReport X | D<w.1}
  have hT (D : ℕ) : MeasurableSet (T D) := (Set.to_countable _).measurableSet
  have hI : ∀ D, M (T D)=largeWordSocketBudget ν D := fun D => withDensity_apply f (hT D)
  have hA : Antitone T := fun _ _ h _ w => h.trans_lt w
  have hf : M (T 0) ≠ ∞ := by
    have hB : IsFiniteMeasure M := isFiniteMeasure_withDensity h
    exact measure_ne_top M _
  have hE : (⋂ D,T D)=∅ := by
    ext w
    simp only [Set.mem_iInter,Set.mem_empty_iff_false]
    exact iff_false_intro (fun h => (lt_irrefl w.1) (h w.1))
  have hLim := tendsto_measure_iInter_atTop (μ:=M) (fun D => (hT D).nullMeasurableSet) hA ⟨0,hf⟩
  rw [hE,measure_empty] at hLim
  exact hLim.congr hI

#print axioms splitLargeWordLaw_preserves_sockets
#print axioms splitLargeWordLaw_count_le
#print axioms largeWordSocketBudget_tendsto
end Response.SATModel.EnergyBridge
