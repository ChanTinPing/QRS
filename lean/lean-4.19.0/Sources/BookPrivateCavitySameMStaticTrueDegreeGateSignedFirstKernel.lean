module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedDuhamel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set NormedSpace intervalIntegral
open scoped Classical Interval BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def degreeGateSignedFirstKernel (A : V→L[ℝ] V) (h s : ℝ) (v : V) : V :=
  ∫ u in (0:ℝ)..s, (exp ((-(s-u)) • A)) (A v + ((2/h)*(u-1)) • v)

theorem degree_gate_signed_exp_increment (A : V→L[ℝ] V) (t B : ℝ) (v : V)
    (ht : 0≤t) (_hB : 0≤B)
    (hOp : ∀ x∈Icc 0 t, ‖exp ((-x) • A)‖≤B) :
    ‖(exp ((-t) • A)) v-v‖ ≤ B*t*‖A v‖ := by
  let E : ℝ→V→L[ℝ] V := fun s=>exp ((-s) • A)
  have hC : Continuous E := by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact hCont.comp (continuous_id.neg.smul continuous_const)
  have hDiff (s : ℝ) : HasDerivAt (fun x=>E x v) (-(E s (A v))) s := by
    have h1 := (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_id s).neg
    have h2 := h1.clm_apply (hasDerivAt_const s v)
    simpa [E,ContinuousLinearMap.comp_apply] using h2
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hC.clm_apply continuous_const).continuousOn (fun s _=>hDiff s)
    ((hC.clm_apply continuous_const).neg.intervalIntegrable 0 t)
  change (∫ s in (0:ℝ)..t,-(E s (A v))) = _ at hInt
  have h0 : E 0 v=v := by simp [E,exp_zero]
  rw [h0] at hInt
  change ‖E t v-v‖≤_
  rw [←hInt]
  have hSup (s : ℝ) (hs : s∈Ι (0:ℝ) t) : ‖-(E s (A v))‖≤B*‖A v‖ := by
    rw [norm_neg]
    have hT : s∈Icc 0 t := by simpa only [uIcc_of_le ht] using uIoc_subset_uIcc hs
    exact ((E s).le_opNorm (A v)).trans (mul_le_mul_of_nonneg_right (hOp s hT) (norm_nonneg _))
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const hSup
  rw [sub_zero,abs_of_nonneg ht] at hBound
  exact hBound.trans_eq (by ring)

theorem degree_gate_signed_kernel_column_error (A : V→L[ℝ] V) (h s B : ℝ) (v : V)
    (hh : 0<h) (hs : 0≤s) (hB : 0≤B)
    (hOp : ∀ x∈Icc 0 s, ‖exp ((-x) • A)‖≤B) :
    ‖degreeGateSignedFirstKernel A h s v-s • (A v)‖ ≤
      s*(B*s*‖A (A v)‖+B*((2/h)*(s+1))*‖v‖) := by
  let E : ℝ → V→L[ℝ] V := fun u=>exp ((-(s-u)) • A)
  let f := fun u=>E u (A v + ((2/h)*(u-1)) • v)
  have hC : Continuous E := by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact hCont.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)
  have hF : Continuous f := hC.clm_apply
    (continuous_const.add (((continuous_const.mul (continuous_id.sub continuous_const))).smul continuous_const))
  change ‖(∫ u in (0:ℝ)..s,f u)-s • (A v)‖≤_
  rw [←show (∫ _u in (0:ℝ)..s,A v)=s • (A v) by simp,←intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
  have hU (x : ℝ) (hx : x∈Ι (0:ℝ) s) :
      ‖f x-A v‖ ≤ B*s*‖A (A v)‖+B*((2/h)*(s+1))*‖v‖ := by
    have hx' : x∈Icc 0 s := by simpa only [uIcc_of_le hs] using uIoc_subset_uIcc hx
    have hW : s-x∈Icc 0 s := ⟨by linarith [hx'.2],by linarith [hx'.1]⟩
    have hOld := degree_gate_signed_exp_increment A (s-x) B (A v) hW.1 hB
      (fun y hy=>hOp y ⟨hy.1,hy.2.trans hW.2⟩)
    have hK : ‖E x (A v)-A v‖≤B*s*‖A (A v)‖ := hOld.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW.2 hB) (norm_nonneg _))
    have hAbs : |x-1|≤s+1 := by
      apply abs_le.mpr
      constructor <;> linarith [hx'.1,hx'.2]
    have hBnd : ‖E x (((2/h)*(x-1)) • v)‖≤B*((2/h)*(s+1))*‖v‖ := by
      refine ((E x).le_opNorm _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤2/h)]
      calc
        _ ≤ B*((2/h)*(s+1)*‖v‖) := mul_le_mul (hOp _ hW)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAbs (by positivity)) (norm_nonneg _))
          (by positivity) hB
        _ = _ := by ring
    change ‖E x (A v + ((2/h)*(x-1)) • v)-A v‖≤_
    rw [map_add,add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add hK hBnd)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const hU
  rw [sub_zero,abs_of_nonneg hs] at hBound
  exact hBound.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
