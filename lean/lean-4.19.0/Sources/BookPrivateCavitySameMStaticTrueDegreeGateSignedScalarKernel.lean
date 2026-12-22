module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedSecondKernel
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set NormedSpace intervalIntegral
open scoped Classical Interval BigOperators RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem degree_gate_signed_exp_shifted_second (A : V→L[ℝ] V) (t B : ℝ) (x v : V)
    (ht : 0≤t) (hB : 0≤B)
    (hSym : ∀ u w : V, ⟪u,A w⟫=⟪A u,w⟫)
    (hOp : ∀ u∈Icc 0 t, ‖exp ((-u) • A)‖≤B) :
    |⟪x,(exp ((-t) • A)) (A v)-A v+t • A (A v)⟫| ≤
    ‖A x‖*(B*t^2*‖A (A v)‖) := by
  let E := exp ((-t) • A)
  have hc : Commute A E := ((Commute.refl A).smul_right (-t)).exp_right
  have hv : E (A v)=A (E v) :=
    DFunLike.congr_fun hc.eq.symm v
  change |⟪x,E (A v)-A v+t • A (A v)⟫|≤_
  rw [hv,←map_sub,←map_smul,←map_add,hSym]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (degree_gate_signed_exp_second_increment A t B v ht hB hOp) (norm_nonneg _))

theorem degree_gate_signed_exp_shifted_first (A : V→L[ℝ] V) (t B : ℝ) (x v : V)
    (ht : 0≤t) (_hB : 0≤B)
    (hSym : ∀ u w : V, ⟪u,A w⟫=⟪A u,w⟫)
    (hOp : ∀ u∈Icc 0 t, ‖exp ((-u) • A)‖≤B) :
    |⟪x,(exp ((-t) • A)) v-v⟫| ≤ B*t*‖A x‖*‖v‖ := by
  let E : ℝ→V→L[ℝ] V := fun s=>exp ((-s) • A)
  let F : ℝ→ℝ := fun s=>⟪x,E s v⟫
  have hC : Continuous E := by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact hCont.comp (continuous_id.neg.smul continuous_const)
  have hDiff (s : ℝ) : HasDerivAt F (-⟪A x,E s v⟫) s := by
    have h1 := (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_id s).neg
    have h2 := h1.clm_apply (hasDerivAt_const s v)
    have h3 := HasDerivAt.inner ℝ (hasDerivAt_const s x) h2
    have hc : Commute A (E s) := ((Commute.refl A).smul_right (-s)).exp_right
    have hv : E s (A v)=A (E s v) := DFunLike.congr_fun hc.eq.symm v
    have h4 : ⟪x,E s (A v)⟫=⟪A x,E s v⟫ := by rw [hv,hSym]
    have hg : HasDerivAt F (-⟪x,E s (A v)⟫) s := by
      simpa [F,E,ContinuousLinearMap.comp_apply] using h3
    rwa [h4] at hg
  have hCont : Continuous F := continuous_const.inner (hC.clm_apply continuous_const)
  have hDerC : Continuous (fun s=>-⟪A x,E s v⟫) :=
    (continuous_const.inner (hC.clm_apply continuous_const)).neg
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hCont.continuousOn
    (fun s _=>hDiff s) (hDerC.intervalIntegrable 0 t)
  have hSup (s : ℝ) (hs : s∈Ι (0:ℝ) t) : ‖-⟪A x,E s v⟫‖≤‖A x‖*(B*‖v‖) := by
    rw [norm_neg,Real.norm_eq_abs]
    have hs' : s∈Icc 0 t := by simpa only [uIcc_of_le ht] using uIoc_subset_uIcc hs
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((E s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hOp s hs') (norm_nonneg _)))
      (norm_nonneg _))
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hSup
  rw [sub_zero,abs_of_nonneg ht,hInt,Real.norm_eq_abs] at hb
  have h0 : F 0=⟪x,v⟫ := by simp [F,E,exp_zero]
  rw [h0] at hb
  simpa [F,E,inner_sub_right,mul_assoc,mul_left_comm,mul_comm] using hb

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
