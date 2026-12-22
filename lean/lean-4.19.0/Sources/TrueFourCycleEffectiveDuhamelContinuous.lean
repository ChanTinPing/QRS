module

public import TrueFourCycleEffectiveFlatDuhamel
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory intervalIntegral
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def effectiveDuhamelKernel (right : Bool) (P : A) (R f : ℝ→A) (a b : ℝ) : A :=
  - ∫ s in a..b,
    if right then f s*R s*effectiveFlatBackward P b s
    else effectiveFlatBackward P b s*R s*f s

def effectiveDuhamelBase (right : Bool) (R f : ℝ→A) (s : ℝ) : A :=
  if right then f s*R s else R s*f s

def effectiveDuhamelInsert (right : Bool) (P : A) (R f : ℝ→A) (s : ℝ) : A :=
  if right then effectiveDuhamelBase right R f s*P
    else P*effectiveDuhamelBase right R f s

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem effective_duhamel_base_continuous (right : Bool) {R f : ℝ→A}
    (hR : Continuous R) (hf : Continuous f) :
    Continuous (effectiveDuhamelBase right R f) := by
  cases right
  · change Continuous (R * f)
    exact hR.mul hf
  · change Continuous (f * R)
    exact hf.mul hR

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem effective_duhamel_insert_continuous (right : Bool) (P : A) {R f : ℝ→A}
    (hR : Continuous R) (hf : Continuous f) :
    Continuous (effectiveDuhamelInsert right P R f) := by
  have hG := effective_duhamel_base_continuous right hR hf
  cases right
  · change Continuous ((fun _ : ℝ => P) * effectiveDuhamelBase false R f)
    exact continuous_const.mul hG
  · change Continuous (effectiveDuhamelBase true R f * (fun _ : ℝ => P))
    exact hG.mul continuous_const

omit [CompleteSpace A] in
theorem effective_duhamel_integrand_expand (right : Bool) (P : A) (R f : ℝ→A) (b s : ℝ) :
    (if right then f s*R s*effectiveFlatBackward P b s
     else effectiveFlatBackward P b s*R s*f s) =
    effectiveDuhamelBase right R f s +
      Real.exp (-b) • (Real.exp s • effectiveDuhamelInsert right P R f s) -
      effectiveDuhamelInsert right P R f s := by
  have h : Real.exp (s-b)=Real.exp (-b)*Real.exp s := by rw [sub_eq_add_neg,add_comm,Real.exp_add]
  cases right
  · simp [effectiveFlatBackward,effectiveDuhamelBase,effectiveDuhamelInsert,
      h, smul_smul,sub_smul,add_mul,mul_assoc,add_sub_assoc,sub_mul]
  · simp [effectiveFlatBackward,effectiveDuhamelBase,effectiveDuhamelInsert,
      h, smul_smul,sub_smul,mul_add,mul_assoc,add_sub_assoc,mul_sub]

omit [CompleteSpace A] in
theorem effective_duhamel_kernel_expand (right : Bool) (P : A) (R f : ℝ→A)
    (hR : Continuous R) (hf : Continuous f) (a b : ℝ) :
    effectiveDuhamelKernel right P R f a b =
      - ((∫ s in a..b,effectiveDuhamelBase right R f s) +
        Real.exp (-b) • (∫ s in a..b,Real.exp s • effectiveDuhamelInsert right P R f s) -
        ∫ s in a..b,effectiveDuhamelInsert right P R f s) := by
  have hG := effective_duhamel_base_continuous right hR hf
  have hJ := effective_duhamel_insert_continuous right P hR hf
  have hE := Real.continuous_exp.smul hJ
  have hWeighted : Continuous (fun s : ℝ =>
      Real.exp (-b) • (Real.exp s • effectiveDuhamelInsert right P R f s)) :=
    continuous_const.smul hE
  have hSum : Continuous (fun s : ℝ => effectiveDuhamelBase right R f s +
      Real.exp (-b) • (Real.exp s • effectiveDuhamelInsert right P R f s)) :=
    hG.add hWeighted
  unfold effectiveDuhamelKernel
  simp_rw [effective_duhamel_integrand_expand]
  rw [intervalIntegral.integral_sub (hSum.intervalIntegrable a b) (hJ.intervalIntegrable a b),
    intervalIntegral.integral_add (hG.intervalIntegrable a b) (hWeighted.intervalIntegrable a b),
    intervalIntegral.integral_smul]

omit [CompleteSpace A] in
theorem effective_duhamel_kernel_continuous (right : Bool) (P : A) (R f : ℝ→A)
    (hR : Continuous R) (hf : Continuous f) (a : ℝ) :
    Continuous (effectiveDuhamelKernel right P R f a) := by
  have hG := effective_duhamel_base_continuous right hR hf
  have hJ := effective_duhamel_insert_continuous right P hR hf
  have hE := Real.continuous_exp.smul hJ
  change Continuous (fun b=>effectiveDuhamelKernel right P R f a b)
  simp_rw [effective_duhamel_kernel_expand right P R f hR hf a]
  exact (((continuous_primitive (fun u v=>hG.intervalIntegrable u v) a).add
    ((Real.continuous_exp.comp continuous_neg).smul
      (continuous_primitive (fun u v=>hE.intervalIntegrable u v) a))).sub
    (continuous_primitive (fun u v=>hJ.intervalIntegrable u v) a)).neg

#print axioms effective_duhamel_kernel_continuous
end
end JSP960.TrueFourCycle
