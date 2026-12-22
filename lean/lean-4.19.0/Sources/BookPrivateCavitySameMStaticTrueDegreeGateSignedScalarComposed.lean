module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedScalarIntegrated
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set NormedSpace intervalIntegral
open scoped RealInnerProductSpace Interval
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem degree_gate_signed_scalar_kernel_composed_error (A : V→L[ℝ] V)
    (B h s : ℝ) (x v : V) (hB : 0≤B) (hh : 0<h) (hs : 0≤s)
    (hSym : ∀ u w : V, ⟪u,A w⟫=⟪A u,w⟫)
    (hOp : ∀ u∈Icc 0 s, ‖exp ((-u) • A)‖≤B) :
    |⟪x,degreeGateSignedFirstKernel A h s (A v)⟫-s*⟪A x,A v⟫| ≤
      s*(B*s*‖A x‖*‖A (A v)‖+((2/h)*(s+1))*B*‖x‖*‖A v‖) := by
  let E : ℝ→V→L[ℝ] V := fun u=>exp ((-(s-u)) • A)
  let f : ℝ→V := fun u=>E u (A (A v)+((2/h)*(u-1)) • A v)
  have hC : Continuous E := by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact hCont.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)
  have hF : Continuous f := hC.clm_apply
    (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const))
  let L : V→L[ℝ] ℝ := innerSL ℝ x
  have hLi : (∫ u in (0:ℝ)..s,⟪x,f u⟫)=⟪x,degreeGateSignedFirstKernel A h s (A v)⟫ := by
    change (∫ u in (0:ℝ)..s,L (f u))=L (∫ u in (0:ℝ)..s,f u)
    exact L.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)
  have hConst : (∫ _ in (0:ℝ)..s,⟪A x,A v⟫)=s*⟪A x,A v⟫ := by simp
  rw [←hLi,←hConst,←intervalIntegral.integral_sub
    ((continuous_const.inner hF).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
  have hK (u : ℝ) (hu : u∈Ι (0:ℝ) s) :
      ‖⟪x,f u⟫-⟪A x,A v⟫‖ ≤ B*s*‖A x‖*‖A (A v)‖+((2/h)*(s+1))*B*‖x‖*‖A v‖ := by
    have hu' : u∈Icc (0:ℝ) s := by simpa only [uIcc_of_le hs] using uIoc_subset_uIcc hu
    have ht : s-u∈Icc (0:ℝ) s := ⟨by linarith [hu'.2],by linarith [hu'.1]⟩
    have hLe := degree_gate_signed_exp_shifted_first A (s-u) B x (A (A v)) ht.1 hB hSym
      (fun w hw=>hOp w ⟨hw.1,hw.2.trans ht.2⟩)
    have ht' : |u-1|≤s+1 := abs_le.mpr ⟨by linarith [hu'.1],by linarith [hu'.2]⟩
    have hSc : |(2/h)*(u-1)|≤(2/h)*(s+1) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2/h)]
      exact mul_le_mul_of_nonneg_left ht' (by positivity)
    rw [Real.norm_eq_abs]
    rw [show ⟪x,f u⟫-⟪A x,A v⟫ =
      (⟪x,E u (A (A v))⟫-⟪x,A (A v)⟫)+((2/h)*(u-1))*⟪x,E u (A v)⟫ by
      dsimp only [f]
      rw [map_add,map_smul,inner_add_right,real_inner_smul_right,hSym x (A v)]
      ring]
    rw [inner_sub_right] at hLe
    refine (abs_add_le _ _).trans (add_le_add (hLe.trans ?_) ?_)
    · gcongr
      exact ht.2
    · rw [abs_mul]
      have hI : |⟪x,E u (A v)⟫|≤B*‖x‖*‖A v‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hNorm := ((E u).le_opNorm (A v)).trans (mul_le_mul_of_nonneg_right (hOp (s-u) ht) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)).trans_eq (by ring)
      exact (mul_le_mul hSc hI (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hK
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs] at H
  exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
