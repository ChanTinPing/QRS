module

public import SATReverseLiveWordReply
public import SATReverseTensorTV
public import SATReverseHistoryVanish
@[expose] public section

/-! Passing from information paid at the original socket to the
actual mean of conditional total variations. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

theorem tv_law_bound (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ : 0<δ) :
    ENNReal.ofReal (jointEventTV P Q) ≤ ENNReal.ofReal δ + ENNReal.ofReal (1/δ) * klDiv P Q := by
  by_cases hh : klDiv P Q=∞
  · rw [hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',add_top]
    exact le_top
  have he : jointEventTV P Q ≤ δ + (1/δ)*(klDiv P Q).toReal := by
    apply csSup_le (eventValues_nonempty ..)
    rintro _ ⟨T,_,rfl⟩
    have ht := measurable_event_kl P Q (s:=T) hh
    rw [sq_abs] at ht
    field_simp
    nlinarith only [ht,sq_nonneg (P.real T-Q.real T-2*δ)]
  refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
  rw [ENNReal.ofReal_add hδ.le (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hh]

def massFactor : ℝ≥0∞ := 3 * ENNReal.ofReal Boundary.density

theorem massFactor_ne : massFactor ≠ 0 :=
  mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr Boundary.density_pos).ne'

theorem signed_mean_bound {d : ℕ}
    (P Q : SignedLiteralEdgeReport d → Measure A)
    [∀ a,IsProbabilityMeasure (P a)] [∀ a,IsProbabilityMeasure (Q a)]
    {δ : ℝ} (hδ : 0<δ) {B : ℝ≥0∞}
    (hb : (∑' a,(nativeLiteralWordSides d).portMass a * klDiv (P a) (Q a))≤B) :
    ENNReal.ofReal (∫ a,jointEventTV (P a) (Q a) ∂signedActualEdgeLaw d)
      ≤ ENNReal.ofReal δ + ENNReal.ofReal (1/δ) * (massFactor⁻¹ * B) := by
  let μ := signedActualEdgeLaw d
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2 inferInstance
  let g := fun a=>jointEventTV (P a) (Q a)
  have hg : Integrable g μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun a=>by rw [Real.norm_of_nonneg (jointEventTV_nonneg ..)];exact jointEventTV_le_one ..)
  have ht : massFactor ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hB : (∫⁻ a,klDiv (P a) (Q a) ∂μ) ≤ massFactor⁻¹ * B := by
    rw [lintegral_countable']
    refine le_trans ?_ (mul_le_mul_right hb _)
    rw [← ENNReal.tsum_mul_left]
    refine (_root_.tsum_le_tsum (α := ENNReal)) fun a=>?_
    change klDiv (P a) (Q a) * μ {a} ≤ massFactor⁻¹ * (realSignedSocketIntensity d {a} * klDiv (P a) (Q a))
    rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul]
    change _ ≤ massFactor⁻¹ * ((massFactor * μ {a}) * klDiv (P a) (Q a))
    rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel massFactor_ne ht,one_mul,mul_comm]
  rw [ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun a=>jointEventTV_nonneg ..)]
  refine (lintegral_mono (μ:=μ) (fun a=>tv_law_bound (P a) (Q a) hδ)).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul _ (measurable_of_countable _)]
  exact add_le_add le_rfl (mul_le_mul_right hB _)

#print axioms signed_mean_bound
end Response.SATModel.ReverseReport
