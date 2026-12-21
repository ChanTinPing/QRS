module

public import SATEnergyProjectiveTrajectory
@[expose] public section

/-!
# Join measurable conditional finite reports with one random environment

Weights are indexed by a common countable code, including zero weights
for impossible shapes. Refinement may forget different parts of the
code in different environments. The entire environment is literally the
same at all depths. No choice of a measurable family of abstract
conditional probability distributions is needed.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory
namespace Response.SATModel.EnergyBridge

variable {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C]

structure CountableTapeSpec (Ω : Type) [MeasurableSpace Ω] (C : Type := ℕ) [MeasurableSpace C] where
  weight : ℕ → Ω → C → ℝ≥0∞
  trim : ℕ → Ω → C → C
  weight_meas : ∀ n j,Measurable (fun w => weight n w j)
  mass_one : ∀ n w, ∑' j,weight n w j = 1
  trim_meas : ∀ n,Measurable (fun p : Ω × C => trim n p.1 p.2)
  project : ∀ n w j,
    (∑' i, if trim n w i = j then weight (n+1) w i else 0) = weight n w j

namespace CountableTapeSpec
variable [Countable C] [DiscreteMeasurableSpace C] (T : CountableTapeSpec Ω C)

def conditionalTape (n : ℕ) : Kernel Ω C where
  toFun w := Measure.sum (fun j => T.weight n w j • Measure.dirac j)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.sum_apply _ hs,_root_.smul_apply,smul_eq_mul]
    exact Measurable.tsum (fun j => (T.weight_meas n j).mul measurable_const)

theorem conditionalTape_atom (n : ℕ) (w : Ω) (j : C) :
    T.conditionalTape n w {j} = T.weight n w j := by
  change Measure.sum (fun i => T.weight n w i • Measure.dirac i) {j} = _
  rw [Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single j]
  · simp
  · intro i hi
    simp [Set.indicator,hi]

instance (n : ℕ) : IsMarkovKernel (T.conditionalTape n) :=
  ⟨fun w => ⟨by
    change Measure.sum (fun j => T.weight n w j • Measure.dirac j) Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa only [_root_.smul_apply,measure_univ,smul_eq_mul,mul_one] using T.mass_one n w⟩⟩

theorem conditionalTape_trim (n : ℕ) (w : Ω) :
    Measure.map (T.trim n w) (T.conditionalTape (n+1) w) = T.conditionalTape n w := by
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),T.conditionalTape_atom]
  change Measure.sum (fun i => T.weight (n+1) w i • Measure.dirac i) ((T.trim n w) ⁻¹' {j}) = _
  have hm : Measurable (T.trim n w) := Measurable.of_discrete
  rw [Measure.sum_apply _ ((measurableSet_singleton j).preimage hm)]
  convert T.project n w j using 1
  apply tsum_congr
  intro i
  rw [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply]
  by_cases h : T.trim n w i = j <;> simp [Set.indicator,h]

def observedWindow (μ : Measure Ω) (n : ℕ) : Measure (Ω × C) := μ ⊗ₘ T.conditionalTape n

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (T.observedWindow μ n) := by
  unfold observedWindow
  infer_instance

def trimWindow (n : ℕ) (p : Ω × C) := (p.1,T.trim n p.1 p.2)

omit [Countable C] [DiscreteMeasurableSpace C] in
theorem trimWindow_measurable (n : ℕ) : Measurable (T.trimWindow n) :=
  measurable_fst.prodMk (T.trim_meas n)

theorem observedWindow_project (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    Measure.map (T.trimWindow n) (T.observedWindow μ (n+1)) = T.observedWindow μ n := by
  ext s hs
  unfold observedWindow
  rw [Measure.map_apply (T.trimWindow_measurable n) hs,
    Measure.compProd_apply (hs.preimage (T.trimWindow_measurable n)),Measure.compProd_apply hs]
  congr 1
  funext w
  rw [← T.conditionalTape_trim n w,Measure.map_apply Measurable.of_discrete (hs.preimage measurable_prodMk_left)]
  rfl

variable [StandardBorelSpace Ω] [Nonempty Ω] [Nonempty C]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def observedWhole : Measure (ℕ → Ω × C) :=
  projectiveTrajectory (T.observedWindow μ) T.trimWindow

instance : IsProbabilityMeasure (T.observedWhole μ) := by
  unfold observedWhole
  infer_instance

theorem observedWhole_window (n : ℕ) :
    Measure.map (fun p : ℕ → Ω × C => p n) (T.observedWhole μ) = T.observedWindow μ n :=
  all_window_marginals (T.observedWindow μ) T.trimWindow T.trimWindow_measurable (T.observedWindow_project μ) n

theorem observedWhole_cohere :
    ∀ᵐ p ∂T.observedWhole μ,∀ n,p n = T.trimWindow n (p (n+1)) :=
  all_windows_cohere (T.observedWindow μ) T.trimWindow T.trimWindow_measurable (T.observedWindow_project μ)

theorem observedWhole_same_environment :
    ∀ᵐ p ∂T.observedWhole μ,∀ n,(p n).1 = (p 0).1 := by
  filter_upwards [T.observedWhole_cohere μ] with p hp
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg Prod.fst (hp n)).symm.trans ih

end CountableTapeSpec
#print axioms CountableTapeSpec.conditionalTape_trim
#print axioms CountableTapeSpec.observedWindow_project
#print axioms CountableTapeSpec.observedWhole_window
#print axioms CountableTapeSpec.observedWhole_same_environment
end Response.SATModel.EnergyBridge