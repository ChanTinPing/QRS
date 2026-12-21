module

public import SATEnergyCavityPorts
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
@[expose] public section

/-! Measurable cavity lifting. Use the *kernel* Radon–Nikodym derivative
rather than choosing a version separately for each full bare tree. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Boundary ER

variable {X Q : Type} [MeasurableSpace X] [MeasurableSpace Q]
  {p : X → UnitInterval} {R : X → Bool → ProbabilityMeasure Q}

def ReaderMeas (R : X → Bool → ProbabilityMeasure Q) : Prop :=
  ∀ b, Measurable (fun x => (R x b : Measure Q))

theorem soup_prob (x : UnitInterval) (r : Bool → ProbabilityMeasure Q) :
    IsProbabilityMeasure (soup x r) := by
  constructor
  simp only [soup,_root_.add_apply,_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [←ENNReal.ofReal_add x.property.1 (sub_nonneg.mpr x.property.2),
    show x.val + (1 - x.val) = 1 by ring,
    ENNReal.ofReal_one]

def trueKernel (hp : Measurable p) (hR : ReaderMeas R) : Kernel X Q where
  toFun x := ENNReal.ofReal (p x).val • (R x true : Measure Q)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [_root_.smul_apply,smul_eq_mul]
    exact hp.subtypeVal.ennreal_ofReal.mul ((Measure.measurable_coe hs).comp (hR true))

def mixKernel (hp : Measurable p) (hR : ReaderMeas R) : Kernel X Q where
  toFun x := soup (p x) (R x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [soup,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    exact (hp.subtypeVal.ennreal_ofReal.mul ((Measure.measurable_coe hs).comp (hR true))).add
      ((measurable_const.sub hp.subtypeVal).ennreal_ofReal.mul
        ((Measure.measurable_coe hs).comp (hR false)))

instance mix_markov (hp : Measurable p) (hR : ReaderMeas R) :
    IsMarkovKernel (mixKernel hp hR) := ⟨fun x => soup_prob (p x) (R x)⟩

theorem true_le_mix (hp : Measurable p) (hR : ReaderMeas R) :
    trueKernel hp hR ≤ mixKernel hp hR := by
  intro x s
  change _ ≤ soup (p x) (R x) s
  rw [soup, _root_.add_apply]
  exact le_add_of_nonneg_right (bot_le : (0:ℝ≥0∞) ≤ _)

instance true_finite (hp : Measurable p) (hR : ReaderMeas R) :
    IsFiniteKernel (trueKernel hp hR) :=
  isFiniteKernel_of_le (true_le_mix hp hR)

variable [MeasurableSpace.CountablyGenerated Q]

def readBit (hp : Measurable p) (hR : ReaderMeas R) (x : X) (q : Q) : UnitInterval :=
  ⟨min (((trueKernel hp hR).rnDeriv (mixKernel hp hR) x q).toReal) 1,
    le_min ENNReal.toReal_nonneg zero_le_one,min_le_right _ _⟩

theorem readBit_meas (hp : Measurable p) (hR : ReaderMeas R) :
    Measurable (Function.uncurry (readBit hp hR)) :=
  ((Kernel.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const).subtype_mk

theorem readBit_bayes (hp : Measurable p) (hR : ReaderMeas R) (x : X) (T : Set Q)
    (hT : MeasurableSet T) :
    ∫⁻ q in T, ENNReal.ofReal (readBit hp hR x q).val ∂soup (p x) (R x) =
      ENNReal.ofReal (p x).val * (R x true : Measure Q) T := by
  let _ := soup_prob (p x) (R x)
  have h := true_le_mix hp hR x
  refine Eq.trans ?_ (Kernel.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) hT)
  apply setLIntegral_congr_fun_ae hT
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ:=trueKernel hp hR)
    (η:=mixKernel hp hR) (a:=x), Measure.rnDeriv_le_one_of_le h] with q hq hh _
  have he : (trueKernel hp hR).rnDeriv (mixKernel hp hR) x q ≤ 1 := hq.le.trans hh
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top he
  have hl := ENNReal.toReal_mono ENNReal.one_ne_top he
  simp only [ENNReal.toReal_one] at hl
  simp only [readBit,min_eq_left hl,ENNReal.ofReal_toReal hf]

theorem lift_exists (M : Measure X) [IsProbabilityMeasure M]
    (hp : Measurable p) (hR : ReaderMeas R) :
    ∃ ν, Nonempty (Lift M p R ν) := by
  let u := fun z : X × Q => (p z.1,readBit hp hR z.1 z.2)
  have hu : Measurable u := (hp.comp measurable_fst).prodMk (readBit_meas hp hR)
  let ν : SAT.ChannelLaw := ⟨(M ⊗ₘ mixKernel hp hR).map u,(Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance⟩
  refine ⟨ν, ⟨⟨readBit hp hR,readBit_meas hp hR,ae_of_all _ (readBit_bayes hp hR),?_⟩⟩⟩
  intro T hT
  change ((M ⊗ₘ mixKernel hp hR).map u) T = _
  rw [Measure.map_apply hu hT,Measure.compProd_apply (hu hT)]
  refine lintegral_congr fun x => ?_
  exact (Measure.map_apply (hu.comp measurable_prodMk_left) hT).symm

#print axioms lift_exists
end Response.SATModel.ReverseReport.Cavity
