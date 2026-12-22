module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedDeriv
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset MeasureTheory NormedSpace intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

variable {E T : Type*} [Fintype E] [DecidableEq E] [Fintype T]

theorem degree_gate_operator_mixed_apply_bound (A : (E→ℝ)→L[ℝ] (E→ℝ))
    (w : E→T→ℝ) (M : ℝ) (hM : 0≤M) (hW : ∀ i,∑ τ,|w i τ|≤M) :
    ∀ i,∑ τ,|A (fun j=>w j τ) i|≤‖A‖*M := by
  have hN := (degree_gate_mix_norm_le _ _ hM).mpr hW
  have h := ((degreeGateMixedLift A : DegreeGateMixed E T→L[ℝ] DegreeGateMixed E T).le_opNorm (degreeGateMix w)).trans
    (mul_le_mul (degree_gate_mixed_lift_opNorm (T:=T) A) hN (norm_nonneg _) (norm_nonneg _))
  have hRep : (degreeGateMixedLift A) (degreeGateMix w)=
      degreeGateMix (fun i τ=>A (fun j=>w j τ) i) := by
    funext i
    apply PiLp.ext
    intro τ
    exact degree_gate_mixed_lift_apply A (degreeGateMix w) i τ
  rw [hRep] at h
  exact (degree_gate_mix_norm_le _ _ (by positivity)).mp h

def degreeGateKernelAsMap (A : (E→ℝ)→L[ℝ] (E→ℝ)) (h s : ℝ) : (E→ℝ)→L[ℝ] (E→ℝ) :=
  ∫ u in (0:ℝ)..s,(exp ((-(s-u)) • A))*(A+((2/h)*(u-1)) • (1:(E→ℝ)→L[ℝ] (E→ℝ)))

omit [DecidableEq E] in
theorem degree_gate_kernel_as_map_apply (A : (E→ℝ)→L[ℝ] (E→ℝ)) (h s : ℝ) (v : E→ℝ) :
    degreeGateKernelAsMap A h s v=degreeGateSignedFirstKernel A h s v := by
  let F (u : ℝ) := (exp ((-(s-u)) • A))*(A+((2/h)*(u-1)) • (1:(E→ℝ)→L[ℝ] (E→ℝ)))
  have hC : Continuous F := by
    have hCont : Continuous (exp : ((E → ℝ) →L[ℝ] (E → ℝ)) → ((E → ℝ) →L[ℝ] (E → ℝ))) :=
      continuous_iff_continuousAt.mpr (fun a => (exp_analytic (𝕂 := ℝ) a).continuousAt)
    exact (hCont.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)).mul
      (continuous_const.add (((continuous_const.mul (continuous_id.sub continuous_const))).smul continuous_const))
  have hI : IntervalIntegrable F volume 0 s := hC.intervalIntegrable 0 s
  let L := ContinuousLinearMap.apply ℝ (E→ℝ) v
  change L (∫ u in (0:ℝ)..s,F u)=_
  rw [←L.intervalIntegral_comp_comm hI]
  apply intervalIntegral.integral_congr
  intro u _
  change F u v=_
  rfl

set_option maxHeartbeats 1000000 in
omit [DecidableEq E] in
theorem degree_gate_kernel_as_map_norm (A : (E→ℝ)→L[ℝ] (E→ℝ)) (P h s : ℝ)
    (hP : 0≤P) (hh : 0<h) (hs : 0≤s)
    (hExp : ∀ u∈Icc 0 s,‖exp ((-u) • A)‖≤P) :
    ‖degreeGateKernelAsMap A h s‖≤s*P*(‖A‖+(2/h)*(s+1)) := by
  let F (u : ℝ) := (exp ((-(s-u)) • A))*(A+((2/h)*(u-1)) • (1:(E→ℝ)→L[ℝ] (E→ℝ)))
  have hBound (u : ℝ) (hu : u∈Ι (0:ℝ) s) : ‖F u‖ ≤ P*(‖A‖+(2/h)*(s+1)) := by
    have hu' : u∈Icc (0:ℝ) s := by simpa only [uIcc_of_le hs] using uIoc_subset_uIcc hu
    have ht : s-u∈Icc (0:ℝ) s := ⟨by linarith [hu'.2],by linarith [hu'.1]⟩
    have hu'' : |u-1|≤s+1 := abs_le.mpr ⟨by linarith [hu'.1],by linarith [hu'.2]⟩
    have hScal : ‖((2/h)*(u-1)) • (1:(E→ℝ)→L[ℝ] (E→ℝ))‖ ≤ (2/h)*(s+1) := by
      refine (norm_smul_le ((2/h)*(u-1)) (1:(E→ℝ)→L[ℝ] (E→ℝ))).trans ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤2/h)]
      have hOne : ‖(1:(E→ℝ)→L[ℝ] (E→ℝ))‖≤1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro x
        simp
      exact (mul_le_of_le_one_right (by positivity) hOne).trans
        (mul_le_mul_of_nonneg_left hu'' (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul (hExp _ ht)
      ((norm_add_le _ _).trans (add_le_add_right hScal _)) (norm_nonneg _) hP)
  have hM := intervalIntegral.norm_integral_le_of_norm_le_const hBound
  rw [sub_zero,abs_of_nonneg hs] at hM
  exact hM.trans_eq (by ring)

theorem degree_gate_first_kernel_uniform_mixed (A : (E→ℝ)→L[ℝ] (E→ℝ)) (w : E→T→ℝ)
    (M P h s : ℝ) (hM : 0≤M) (hP : 0≤P) (hh : 0<h) (hs : 0≤s)
    (hW : ∀ i,∑ τ,|w i τ|≤M) (hExp : ∀ u∈Icc 0 s,‖exp ((-u) • A)‖≤P) :
    ∀ i,∑ τ,|degreeGateSignedFirstKernel A h s (fun j=>w j τ) i|≤s*P*(‖A‖+(2/h)*(s+1))*M := by
  intro i
  simp_rw [←degree_gate_kernel_as_map_apply]
  exact (degree_gate_operator_mixed_apply_bound (degreeGateKernelAsMap A h s) w M hM hW i).trans
    (mul_le_mul_of_nonneg_right (degree_gate_kernel_as_map_norm A P h s hP hh hs hExp) hM)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
