module

public import Response.SAT.Positive
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)

def mix (P Q : ChannelLaw) (t : UnitInterval) : ChannelLaw :=
  ⟨ENNReal.ofReal (1-t.val) • P.toMeasure + ENNReal.ofReal t.val • Q.toMeasure, by
    constructor
    simp only [_root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr t.property.2) t.property.1,sub_add_cancel,
        ENNReal.ofReal_one]⟩

theorem mix_integral (P Q : ChannelLaw) (t : UnitInterval) {f : Input → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(mix P Q t).toMeasure) =
    (1-t.val) * (∫ x, f x ∂P.toMeasure) + t.val * ∫ x, f x ∂Q.toMeasure := by
  have hi (R : ChannelLaw) : Integrable f R.toMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold mix
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_add_measure ((hi P).smul_measure ENNReal.ofReal_ne_top)
    ((hi Q).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2),ENNReal.toReal_ofReal t.property.1]
  rfl

theorem mix_continuous (P Q : ChannelLaw) : Continuous (mix P Q) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  simp_rw [mix_integral P Q _ f.continuous]
  fun_prop

def origin : UnitInterval := ⟨0,le_rfl,zero_le_one⟩
@[simp] theorem mix_origin (P Q : ChannelLaw) : mix P Q origin = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [mix,origin]


theorem Calibrated.mix {ρ : Law} {μ ν : ChannelLaw} (hm : Calibrated ρ μ)
    (hn : Calibrated ρ ν) (t : UnitInterval) : Calibrated ρ (mix μ ν t) := by
  intro g hg
  rw [mix_integral μ ν t (show Continuous (fun z : Input => g z.1) by fun_prop),
    mix_integral μ ν t (show Continuous (fun z : Input => z.2.val*g z.1) by fun_prop),
    (hm g hg).1,(hn g hg).1,(hm g hg).2,(hn g hg).2]
  constructor <;> ring

def along (μ ν : ChannelLaw) (t : ℝ) :=
  mix μ ν (Set.projIcc 0 1 zero_le_one t)

theorem along_eq (μ ν : ChannelLaw) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    along μ ν t = mix μ ν ⟨t,ht⟩ := by
  unfold along
  rw [Set.projIcc_of_mem _ ht]

@[simp] theorem along_zero (μ ν : ChannelLaw) : along μ ν 0 = μ :=
  (along_eq μ ν (by simp)).trans (mix_origin μ ν)

end Response.SAT
