module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedScalarIntegrand
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set NormedSpace intervalIntegral
open scoped RealInnerProductSpace Interval
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem degree_gate_signed_scalar_kernel_error (A : V→L[ℝ] V)
    (B h s : ℝ) (x v : V) (hB : 0≤B) (hh : 0<h) (hs : 0≤s)
    (hSym : ∀ u w : V, ⟪u,A w⟫=⟪A u,w⟫)
    (hOp : ∀ u∈Icc 0 s, ‖exp ((-u) • A)‖≤B) :
    |⟪x,degreeGateSignedFirstKernel A h s v⟫-
      (s*⟪x,A v⟫-s^2/2*⟪A x,A v⟫+(2/h)*(s^2/2-s)*⟪x,v⟫)| ≤
      s*(‖A x‖*(B*s^2*‖A (A v)‖)+((2/h)*(s+1))*(B*s*‖A x‖*‖v‖)) := by
  let E : ℝ → V→L[ℝ] V := fun u=>exp ((-(s-u)) • A)
  let f : ℝ→V := fun u=>E u (A v + ((2/h)*(u-1)) • v)
  let g : ℝ→ℝ := fun u=>⟪x,A v⟫-(s-u)*⟪A x,A v⟫+((2/h)*(u-1))*⟪x,v⟫
  let G : ℝ→ℝ := fun u=>u*⟪x,A v⟫-(s*u-u^2/2)*⟪A x,A v⟫+((2/h)*(u^2/2-u))*⟪x,v⟫
  have hC : Continuous E := by
    have hCont : Continuous (exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact hCont.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)
  have hF : Continuous f := hC.clm_apply
    (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const))
  have hGc : Continuous g := by fun_prop
  have hGD (u : ℝ) : HasDerivAt G (g u) u := by
    unfold G g
    convert (((hasDerivAt_id u).mul_const ⟪x,A v⟫).sub
      ((((hasDerivAt_id u).const_mul s).sub (((hasDerivAt_id u).pow 2).div_const 2)).mul_const
        ⟪A x,A v⟫)).add
      ((((((hasDerivAt_id u).pow 2).div_const 2).sub (hasDerivAt_id u)).const_mul (2/h)).mul_const
        ⟪x,v⟫) using 1
    · funext z

      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]; ring
  have hGInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuous_iff_continuousAt.mpr (fun u=>(hGD u).continuousAt)).continuousOn
    (fun u _=>hGD u) (hGc.intervalIntegrable 0 s)
  have hGi : (∫ u in (0:ℝ)..s,g u)=s*⟪x,A v⟫-s^2/2*⟪A x,A v⟫+(2/h)*(s^2/2-s)*⟪x,v⟫ := by
    rw [hGInt]
    simp only [G]
    ring
  let L : V→L[ℝ] ℝ := innerSL ℝ x
  have hLi : (∫ u in (0:ℝ)..s,⟪x,f u⟫)=⟪x,degreeGateSignedFirstKernel A h s v⟫ := by
    change (∫ u in (0:ℝ)..s,L (f u))=L (∫ u in (0:ℝ)..s,f u)
    exact L.intervalIntegral_comp_comm (hF.intervalIntegrable _ _)
  rw [←hLi,←hGi,←intervalIntegral.integral_sub
    ((continuous_const.inner hF).intervalIntegrable _ _) (hGc.intervalIntegrable _ _)]
  have hK (u : ℝ) (hu : u∈Ι (0:ℝ) s) :
      ‖⟪x,f u⟫-g u‖≤ ‖A x‖*(B*s^2*‖A (A v)‖)+((2/h)*(s+1))*(B*s*‖A x‖*‖v‖) := by
    have hu' : u∈Icc (0:ℝ) s := by simpa only [uIcc_of_le hs] using uIoc_subset_uIcc hu
    have ht : s-u∈Icc (0:ℝ) s := ⟨by linarith [hu'.2],by linarith [hu'.1]⟩
    rw [Real.norm_eq_abs]
    refine (degree_gate_signed_scalar_parent_integrand A B (s-u) ((2/h)*(u-1)) x v ht.1 hB
      hSym (fun w hw=>hOp w ⟨hw.1,hw.2.trans ht.2⟩)).trans ?_
    have hU : |u-1|≤s+1 := abs_le.mpr ⟨by linarith [hu'.1],by linarith [hu'.2]⟩
    have hSc : |(2/h)*(u-1)|≤(2/h)*(s+1) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2/h)]
      exact mul_le_mul_of_nonneg_left hU (by positivity)
    have ht0 := ht.1
    have ht1 := ht.2
    gcongr
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hK
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs] at H
  exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
