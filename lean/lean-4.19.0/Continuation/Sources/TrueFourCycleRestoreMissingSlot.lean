module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped BigOperators
noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I]

theorem restore_centered_full_prod_split (H : Finset I) (q : ℝ) (v : I→ℝ)
    (hV : ∀ i, i∉H → v i=0) :
    (∏ i,(v i-q)) = (-q)^((Finset.univ\H).card)*(∏ i∈H,(v i-q)) := by
  have hPart := Finset.prod_sdiff (Finset.subset_univ H) (f := fun i=>v i-q)
  rw [←hPart]
  congr 1
  calc
    _ = ∏ _i ∈ Finset.univ\H,-q := by
      apply prod_congr rfl
      intro i hi
      change v i - q = -q
      rw [hV i (Finset.mem_sdiff.mp hi).2,zero_sub]
    _ = _ := Finset.prod_const _

omit [Fintype I] [DecidableEq I] in
theorem restore_centered_product_abs (H : Finset I) (q : ℝ) (v : I→ℝ)
    (hq : q∈Icc (0:ℝ) 1) (hV : ∀ i,v i∈Icc (0:ℝ) 1) :
    |(∏ i∈H,(v i-q))|≤1 := by
  rw [abs_prod]
  exact Finset.prod_le_one (fun _ _=>abs_nonneg _) (fun i _=>
    abs_le.mpr ⟨by linarith [(hV i).1,hq.2],by linarith [(hV i).2,hq.1]⟩)

theorem restore_centered_delta_missing_slot (H : Finset I) (q : ℝ) (v w : I→ℝ)
    (hq : q∈Icc (0:ℝ) 1) (hv0 : ∀ i,i∉H → v i=0) (hw0 : ∀ i,i∉H → w i=0)
    (hv : ∀ i,v i∈Icc (0:ℝ) 1) (hw : ∀ i,w i∈Icc (0:ℝ) 1) :
    |(∏ i,(v i-q))-(∏ i,(w i-q))|≤2*q^((Finset.univ\H).card) := by
  rw [restore_centered_full_prod_split H q v hv0,restore_centered_full_prod_split H q w hw0,
    ←mul_sub,abs_mul,abs_pow,abs_neg,abs_of_nonneg hq.1]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (restore_centered_product_abs H q v hq hv)
      (restore_centered_product_abs H q w hq hw))) (pow_nonneg hq.1 _)).trans_eq (by ring)

/-- Bound the two restoration scoring rules on the already coupled master tape.
    Good agreement is AE, so the atomless tie exclusion is not charged. The
    weight retains every missing rim factor and is not replaced by 1. -/
theorem restore_coupled_difference_missing_slot [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (bad : Set X) (hBad : MeasurableSet bad)
    (q : ℝ) (_hq : q∈Icc (0:ℝ) 1) (H : Finset I) (f g : X→ℝ)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hF : ∀ᵐ x ∂ν, |f x|≤2*q^((Finset.univ\H).card))
    (hG : ∀ᵐ x ∂ν, |g x|≤2*q^((Finset.univ\H).card))
    (hEq : ∀ᵐ x ∂ν, x∉bad→f x=g x) :
    |(∫ x,f x ∂ν)-(∫ x,g x ∂ν)|≤4*q^((Finset.univ\H).card)*(ν bad).toReal := by
  let C := 4*q^((Finset.univ\H).card)
  have hDom : ∀ᵐ x ∂ν, |f x-g x|≤bad.indicator (fun _=>C) x := by
    filter_upwards [hF,hG,hEq] with x hFx hGx hEqx
    by_cases hx : x∈bad
    · rw [Set.indicator_of_mem hx]
      exact (abs_sub _ _).trans ((add_le_add hFx hGx).trans_eq (by unfold C; ring))
    · rw [Set.indicator_of_not_mem hx,hEqx hx,sub_self,abs_zero]
  rw [←integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae (hf.sub hg).abs ((integrable_const C).indicator hBad) hDom).trans_eq ?_
  rw [integral_indicator hBad,setIntegral_const]
  simp only [smul_eq_mul,C,Measure.real,mul_comm]

end
end JSP960.TrueFourCycle
