module

public import TrueFourCycleEffectiveSharedSpokeLogWeight
public import TrueFourCycleEffectiveSharedMarkDyson
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set intervalIntegral
open scoped BigOperators
noncomputable section

theorem effective_heterogeneous_spoke_log_envelope (m : ℝ→ℝ) {C x y : ℝ}
    (h0 : 0 ≤ m (max x y)) (h1 : 0 ≤ m (min x y)) (h2 : m (min x y) ≤ 1)
    (hC : m (max x y) ≤ C*Real.exp (-(max x y))) :
    |Real.exp x*Real.exp y*(m (max x y)*(1-m (min x y)))| ≤ C*Real.exp (min x y) := by
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (mul_nonneg h0 (sub_nonneg.mpr h2)))]
  have hh : m (max x y)*(1-m (min x y)) ≤ C*Real.exp (-(max x y)) :=
    (mul_le_of_le_one_right h0 (by linarith)).trans hC
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [show Real.exp x*Real.exp y*(C*Real.exp (-(max x y))) =
    C*(Real.exp x*Real.exp y*Real.exp (-(max x y))) from by ring,←Real.exp_add,←Real.exp_add]
  congr 2
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]; ring
  · rw [max_eq_left h,min_eq_right h]; ring

theorem effective_signed_shared_spoke_rectangular_anchor {I : Type*} [Fintype I]
    (A C B : ℝ×ℝ→Matrix I I ℝ) {a b p q M : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hp : 0≤p) (hq : 0≤q) (hM : 0≤M)
    (hInt : ∀ i j,Integrable (fun z=>(A z*C z*B z) i j)
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 b))))
    (hCaps : ∀ z∈Ioc 0 a ×ˢ Ioc 0 b,
      (∀ i,columnAbs (A z) i≤p) ∧ (∀ j,rowAbs (B z) j≤q) ∧
      effectiveEntryAbsSum (C z)≤M*Real.exp (min z.1 z.2)) :
    effectiveEntryAbsSum (effectiveEntryIntegral
      ((volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 b)))
      (fun z=>A z*C z*B z)) ≤ (p*q)*M*min (b*Real.exp a) (a*Real.exp b) := by
  let μ := volume.restrict (Ioc 0 a)
  let ν := volume.restrict (Ioc 0 b)
  have hMem : ∀ᵐ z ∂μ.prod ν, z∈Ioc 0 a ×ˢ Ioc 0 b := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hEa : Integrable Real.exp μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp (Real.continuous_exp.intervalIntegrable 0 a)
  have hEb : Integrable Real.exp ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (Real.continuous_exp.intervalIntegrable 0 b)
  have hIa : ∫ x,Real.exp x ∂μ = Real.exp a-1 := by
    change (∫ x in Ioc 0 a,Real.exp x)=_
    rw [←intervalIntegral.integral_of_le ha,integral_exp,Real.exp_zero]
  have hIb : ∫ x,Real.exp x ∂ν = Real.exp b-1 := by
    change (∫ x in Ioc 0 b,Real.exp x)=_
    rw [←intervalIntegral.integral_of_le hb,integral_exp,Real.exp_zero]
  have h1a : ∫ _ : ℝ,(1:ℝ) ∂μ = a := by
    simp [μ,Measure.real,Real.volume_Ioc,ha]
  have h1b : ∫ _ : ℝ,(1:ℝ) ∂ν = b := by
    simp [ν,Measure.real,Real.volume_Ioc,hb]
  have hA : effectiveEntryAbsSum (effectiveEntryIntegral (μ.prod ν) (fun z=>A z*C z*B z)) ≤
      (p*q)*M*(b*Real.exp a) := by
    have h:=effective_anchor_entry_sum_integral (μ.prod ν) A C B (fun z=>M*Real.exp z.1*(1:ℝ))
      (Integrable.mul_prod (hEa.const_mul M) (integrable_const _)) hp hq hInt
      (hMem.mono (fun z hz=>let hc:=hCaps z hz; ⟨hc.1,hc.2.1,
        hc.2.2.trans (by
          change M*Real.exp (min z.1 z.2)≤M*Real.exp z.1*1
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_left _ _)) hM)⟩))
    have hEval := integral_prod_mul (μ:=μ) (ν:=ν) (fun x=>M*Real.exp x) (fun _=>(1:ℝ))
    rw [MeasureTheory.integral_const_mul,hIa,h1b] at hEval
    rw [hEval] at h
    have hm : 0≤(p*q)*M*b := by positivity
    calc
      _ ≤ (p*q)*(M*(Real.exp a-1)*b) := h
      _ = ((p*q)*M*b)*(Real.exp a-1) := by ring
      _ ≤ ((p*q)*M*b)*Real.exp a := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hm
      _ = _ := by ring
  have hB : effectiveEntryAbsSum (effectiveEntryIntegral (μ.prod ν) (fun z=>A z*C z*B z)) ≤
      (p*q)*M*(a*Real.exp b) := by
    have h:=effective_anchor_entry_sum_integral (μ.prod ν) A C B (fun z=>(1:ℝ)*(M*Real.exp z.2))
      (Integrable.mul_prod (integrable_const _) (hEb.const_mul M)) hp hq hInt
      (hMem.mono (fun z hz=>let hc:=hCaps z hz; ⟨hc.1,hc.2.1,
        hc.2.2.trans (by
          change M*Real.exp (min z.1 z.2)≤1*(M*Real.exp z.2)
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_right _ _)) hM)⟩))
    have hEval := integral_prod_mul (μ:=μ) (ν:=ν) (fun _=>(1:ℝ)) (fun y=>M*Real.exp y)
    rw [h1a,MeasureTheory.integral_const_mul M Real.exp,hIb] at hEval
    rw [hEval] at h
    have hm : 0≤(p*q)*M*a := by positivity
    calc
      _ ≤ (p*q)*(a*(M*(Real.exp b-1))) := h
      _ = ((p*q)*M*a)*(Real.exp b-1) := by ring
      _ ≤ ((p*q)*M*a)*Real.exp b := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hm
      _ = _ := by ring
  rcases le_total (b*Real.exp a) (a*Real.exp b) with hab|hab
  · rw [min_eq_left hab]
    exact hA
  · rw [min_eq_right hab]
    exact hB

#print axioms effective_signed_shared_spoke_rectangular_anchor
end
end JSP960.TrueFourCycle
