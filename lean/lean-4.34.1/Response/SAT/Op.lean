module

public import Response.SAT.Prior
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval)

def coupled (μ ν : ChannelLaw) := μ.toMeasure.prod ν.toMeasure
instance coupled_prob (μ ν : ChannelLaw) : IsProbabilityMeasure (coupled μ ν) := by
  unfold coupled; infer_instance

def pairWith (f : UnitInterval → UnitInterval → UnitInterval) (p : Input × Input) : Input :=
  (f p.1.1 p.2.1, f p.1.2 p.2.2)

def mult (x y : UnitInterval) : UnitInterval :=
  ⟨x.val*y.val,mul_nonneg x.property.1 y.property.1,
    (mul_le_of_le_one_right x.property.1 y.property.2).trans x.property.2⟩

def avoid (x y : UnitInterval) : UnitInterval := ⟨stay (x,y),stay_mem _⟩

theorem mult_cont : Continuous (Function.uncurry mult) := by
  unfold Function.uncurry mult
  fun_prop

theorem avoid_cont : Continuous (Function.uncurry avoid) := by
  unfold Function.uncurry avoid stay
  fun_prop

variable {f : UnitInterval → UnitInterval → UnitInterval}

theorem pair_cont (hf : Continuous (Function.uncurry f)) : Continuous (pairWith f) :=
  (hf.comp ((continuous_fst.fst).prodMk continuous_snd.fst)).prodMk
    (hf.comp ((continuous_fst.snd).prodMk continuous_snd.snd))

def pushPair (hf : Continuous (Function.uncurry f)) (μ ν : ChannelLaw) : ChannelLaw :=
  ⟨(coupled μ ν).map (pairWith f),by
    constructor
    rw [Measure.map_apply (pair_cont hf).measurable MeasurableSet.univ]
    simp⟩

def pushScalar (hf : Continuous (Function.uncurry f)) (ρ σ : Law) : Law :=
  ⟨(independent ρ σ).map (Function.uncurry f),by
    constructor
    rw [Measure.map_apply hf.measurable MeasurableSet.univ]
    simp⟩

def AffinePair (f : UnitInterval → UnitInterval → UnitInterval) :=
  (∀ y, ∃ a b : ℝ, ∀ x, (f x y).val = a + b*x.val) ∧
  (∀ x, ∃ a b : ℝ, ∀ y, (f x y).val = a + b*y.val)

theorem mult_affine : AffinePair mult :=
  ⟨fun y => ⟨0,y.val,fun x => by simp [mult,mul_comm]⟩,
    fun x => ⟨0,x.val,fun y => by simp [mult]⟩⟩

theorem avoid_affine : AffinePair avoid :=
  ⟨fun y => ⟨1,-y.val,fun x => by simp [avoid,stay]; ring⟩,
    fun x => ⟨1,-x.val,fun y => by simp [avoid,stay]; ring⟩⟩
variable {ρ : Law} {μ : ChannelLaw}

theorem compact_int {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] {P : Measure X} [IsFiniteMeasure P]
    {v : X → ℝ} (hv : Continuous v) : Integrable v P :=
  hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Calibrated.line (h : Calibrated ρ μ) (g : UnitInterval → ℝ) (hg : Continuous g)
    (a b : ℝ) :
    (∫ q, (a + b*q.2.val) * g q.1 ∂μ.toMeasure) =
      ∫ x, (a + b*x.val) * g x ∂ρ.toMeasure := by
  have h1 : Integrable (fun q : Input => g q.1) μ.toMeasure := compact_int (by fun_prop)
  have h2 : Integrable (fun q : Input => q.2.val * g q.1) μ.toMeasure := compact_int (by fun_prop)
  have h3 : Integrable (fun x : UnitInterval => x.val*g x) ρ.toMeasure := compact_int (by fun_prop)
  simp only [add_mul,mul_assoc]
  rw [integral_add (h1.const_mul _) (h2.const_mul _),
    integral_add ((compact_int hg).const_mul _) (h3.const_mul _)]
  simp only [integral_const_mul,(h g hg).1,(h g hg).2]
end Response.SAT

