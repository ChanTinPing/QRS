module

public import SATReverseEntropyReadout
@[expose] public section

/-! The common-port reference pays conditional entropy on an
arbitrary selected group of sockets. This is an exact inequality,
with no additive log-cardinality or truncation error. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory
namespace Response.SATModel.ReverseReport

def countableSurprisal {X : Type*} [MeasurableSpace X] (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (-Real.log (μ {x}).toReal)

theorem countableInformation_cross {r p : ℝ≥0∞} (hr : r≤1) (hp : p≤1)
    (hAC : p = 0 → r = 0) :
    countableInformation r+r ≤ r*ENNReal.ofReal (-Real.log p.toReal)+p := by
  by_cases hr0 : r=0
  · simp [hr0,countableInformation]
  have hrt : r≠∞ := (hr.trans_lt ENNReal.one_lt_top).ne
  have hpt : p≠∞ := (hp.trans_lt ENNReal.one_lt_top).ne
  have hrr : 0<r.toReal := ENNReal.toReal_pos hr0 hrt
  have hpr : 0<p.toReal := ENNReal.toReal_pos (fun h=>hr0 (hAC h)) hpt
  have hr1 : r.toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr
  have hp1 : p.toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpr hrr)) hrr.le
  rw [Real.log_div hpr.ne' hrr.ne'] at h
  simp_rw [mul_sub,mul_one] at h
  rw [mul_div_cancel₀ _ hrr.ne'] at h
  have hR : r.toReal*(-Real.log r.toReal)+r.toReal ≤
      r.toReal*(-Real.log p.toReal)+p.toReal := by
    linarith only [h]
  have h1 : 0≤r.toReal*(-Real.log r.toReal) :=
    mul_nonneg hrr.le (neg_nonneg.mpr (Real.log_nonpos hrr.le hr1))
  have h2 : 0≤r.toReal*(-Real.log p.toReal) :=
    mul_nonneg hrr.le (neg_nonneg.mpr (Real.log_nonpos hpr.le hp1))
  have hE := ENNReal.ofReal_le_ofReal hR
  rw [ENNReal.ofReal_add h1 hrr.le,ENNReal.ofReal_add h2 hpr.le,
    ENNReal.ofReal_mul hrr.le,ENNReal.ofReal_mul hrr.le,ENNReal.ofReal_toReal hrt,
    ENNReal.ofReal_toReal hpt] at hE
  exact hE

theorem countableMass_sum {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) : (∑' x,μ {x})=μ univ := by
  simpa only [mul_one,one_mul,lintegral_one] using
    (lintegral_countable' (μ:=μ) (fun _ : X=>1)).symm

theorem countableEntropy_le_crossEntropy {X : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hac : Q≪P) :
    countableEntropy Q≤∫⁻ x,countableSurprisal P x ∂Q := by
  have hf (x : X) := countableInformation_cross (prob_le_one (μ:=Q) (s:={x}))
    (prob_le_one (μ:=P) (s:={x})) (fun h=>hac h)
  have hh := (_root_.tsum_le_tsum (α := ENNReal)) hf
  simp only [(_root_.tsum_add (α := ENNReal)),countableMass_sum,measure_univ] at hh
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp ?_
  rw [lintegral_countable']
  simpa only [countableEntropy,countableSurprisal,mul_comm] using hh

theorem scaled_countableEntropy_le_crossEntropy {X : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t : ℝ≥0∞}
    (ht : t≠0) (hSub : t • Q≤P) :
    t*countableEntropy Q≤ ∫⁻ x,countableSurprisal P x ∂(t • Q) := by
  have hAC : Q≪P := by
    intro s hs
    have h := hSub s
    rw [hs,_root_.smul_apply,smul_eq_mul,nonpos_iff_eq_zero,mul_eq_zero] at h
    exact h.resolve_left ht
  rw [lintegral_smul_measure,smul_eq_mul]
  gcongr
  exact countableEntropy_le_crossEntropy P Q hAC

theorem countableSurprisal_map_ae_le {X Y : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X→Y} (hf : Measurable f) :
    ∀ᵐ x ∂μ, countableSurprisal (μ.map f) (f x)≤countableSurprisal μ x := by
  filter_upwards [ae_positive_atomic_mass μ] with x hx
  have hle : μ {x}≤(μ.map f) {f x} := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    exact measure_mono (fun a ha=>by obtain rfl:=Set.mem_singleton_iff.mp ha; rfl)
  have hfN : μ.map f {f x}≠∞ := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    exact measure_ne_top _ _
  exact ENNReal.ofReal_le_ofReal (neg_le_neg
    (Real.log_le_log (ENNReal.toReal_pos hx (measure_ne_top _ _)) (ENNReal.toReal_mono hfN hle)))

theorem mapped_slot_group_budget {X Y : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {t : ℝ≥0∞} (ht : t≠0)
    (hSub : t • Q≤P) {f : X→Y} (hf : Measurable f) :
    t*countableEntropy (Q.map f)≤ ∫⁻ x,countableSurprisal P x ∂(t • Q) := by
  let _ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (Q.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hP : t • Q.map f≤P.map f := by
    rw [← Measure.map_smul t hf.aemeasurable]
    exact Measure.map_mono hSub hf
  have h := scaled_countableEntropy_le_crossEntropy (P.map f) (Q.map f) ht hP
  have hEq : (t • Q).map f=t • Q.map f := Measure.map_smul t hf.aemeasurable
  rw [← hEq] at h
  have hMeas : Measurable (countableSurprisal (P.map f)) := measurable_of_countable _
  rw [lintegral_map hMeas hf] at h
  exact h.trans (lintegral_mono_ae ((Measure.absolutelyContinuous_of_le hSub).ae_le
    (countableSurprisal_map_ae_le P hf)))

#print axioms countableEntropy_le_crossEntropy
#print axioms mapped_slot_group_budget
end Response.SATModel.ReverseReport

