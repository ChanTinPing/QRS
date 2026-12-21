module

public import TrueFourCycleEffectiveSharedSpokeBoundary
public import TrueFourCycleEffectivePhysicalStepTime
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_single_rim_rate {h x : ℝ} (hh : h≠0) :
    effectiveLinkPhaseRate h x*(h*Real.exp (-x))=Real.exp x := by
  unfold effectiveLinkPhaseRate
  rw [div_mul_eq_mul_div, mul_comm h (Real.exp (-x)), ←mul_assoc, mul_div_assoc, div_self hh,mul_one,
    ←Real.exp_add]
  congr 1
  ring

/-- A shared-spoke centre has only one lifetime at the larger mark.
Putting the two terminal Jacobians into its diagonal gives a
zero-safe normalized centre, rather than a potentially undefined
ratio by the product of two arrival survivals. -/
theorem effective_spoke_two_jacobians
    {h a b : ℝ} (hh : h≠0) (R S : Matrix I I ℝ) (d : I→ℝ) :
    (effectiveLinkPhaseRate h a*effectiveLinkPhaseRate h b) •
      (((h*Real.exp (-a)) • R)*Matrix.diagonal d*
        (((h*Real.exp (-b)) • S)ᵀ)) =
      R*Matrix.diagonal (fun i=>Real.exp a*Real.exp b*d i)*Sᵀ := by
  ext i j
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.transpose_smul,Matrix.smul_apply,smul_eq_mul]
  rw [effective_spoke_rim_diagonal_entry R S d, effective_spoke_rim_diagonal_entry R S]
  have hS : (effectiveLinkPhaseRate h a*effectiveLinkPhaseRate h b)*
      ((h*Real.exp (-b))*(h*Real.exp (-a))) = Real.exp a*Real.exp b := by
    calc
      _ = (effectiveLinkPhaseRate h a*(h*Real.exp (-a)))*
         (effectiveLinkPhaseRate h b*(h*Real.exp (-b))) := by ring
      _ = _ := by rw [effective_single_rim_rate hh,effective_single_rim_rate hh]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ((effectiveLinkPhaseRate h a*effectiveLinkPhaseRate h b)*
      ((h*Real.exp (-b))*(h*Real.exp (-a))))*(R i k*d k*S j k) := by ring
    _ = _ := by rw [hS]; ring

#print axioms effective_spoke_two_jacobians
end
end JSP960.TrueFourCycle
