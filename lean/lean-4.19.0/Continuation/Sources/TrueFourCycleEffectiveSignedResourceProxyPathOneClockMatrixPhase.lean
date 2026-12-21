module

public import TrueFourCycleEffectiveSharedSpokePhaseSigned
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set
open scoped Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The meeting mark is a single physical draw, hence precisely one
Jacobian.  Both Dyson arms retain their separate terminal horizons. -/
theorem effective_one_clock_matrix_phase
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    (p q : ℕ) (u v : I) {D U V : ℝ} (hD : 0<D) :
    let t := effectiveLinkPhysicalTime D
    let d := effectiveLinkPhaseRate D
    let F' := fun a=>d a • F (t a)
    let G' := fun a=>d a • G (t a)
    (∫ x in (0:ℝ)..t (min U V),
      (effectiveOperatorMatrix (orderedLinkDyson l x F (fun _=>1) p (t U)) *
        C x * (effectiveOperatorMatrix (orderedLinkDyson r x G (fun _=>1) q (t V)))ᵀ) u v) =
    ∫ a in (0:ℝ)..min U V,
      (effectiveOperatorMatrix (orderedLinkDyson l a F' (fun _=>1) p U) *
        (d a • C (t a)) *
        (effectiveOperatorMatrix (orderedLinkDyson r a G' (fun _=>1) q V))ᵀ) u v := by
  dsimp only
  let t := effectiveLinkPhysicalTime D
  let d := effectiveLinkPhaseRate D
  let L := fun x=>effectiveOperatorMatrix (orderedLinkDyson l x F (fun _=>1) p (t U))
  let R := fun x=>effectiveOperatorMatrix (orderedLinkDyson r x G (fun _=>1) q (t V))
  have hL : Continuous L := effective_operator_matrix_continuous.comp
    ((effective_ordered_dyson_joint_continuous l F _ hF continuous_const p).comp
      (continuous_id.prodMk continuous_const))
  have hR : Continuous R := effective_operator_matrix_continuous.comp
    ((effective_ordered_dyson_joint_continuous r G _ hG continuous_const q).comp
      (continuous_id.prodMk continuous_const))
  have hT : Continuous (fun M : Matrix I I ℝ=>Mᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  let f := fun x=>(L x * C x * (R x)ᵀ) u v
  have hf : Continuous f :=
    (continuous_apply v).comp ((continuous_apply u).comp ((hL.mul hC).mul (hT.comp hR)))
  have hDer (x : ℝ) : HasDerivAt t (d x) x :=
    effective_link_physical_time_deriv D x hD
  have hDc : Continuous d := effective_phase_rate_continuous D
  have hSub := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=min U V) (fun x _=>hDer x) hDc.continuousOn hf
  have hz : t 0=0 := effective_link_physical_time_zero D
  rw [hz] at hSub
  change (∫ x in (0:ℝ)..t (min U V),f x)=_
  rw [←hSub]
  apply intervalIntegral.integral_congr
  intro a _
  dsimp [f,L,R]
  rw [effective_ordered_link_dyson_time_change l hD a F (fun _=>1) hF continuous_const p U,
    effective_ordered_link_dyson_time_change r hD a G (fun _=>1) hG continuous_const q V]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  exact mul_comm _ (d a)

#print axioms effective_one_clock_matrix_phase
end
end JSP960.TrueFourCycle
