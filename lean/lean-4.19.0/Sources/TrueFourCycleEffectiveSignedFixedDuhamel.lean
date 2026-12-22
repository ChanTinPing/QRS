module

public import TrueFourCycleEffectiveDuhamelEntryChart
public import TrueFourCycleEffectiveDysonSolution
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory NormedSpace intervalIntegral
open scoped Interval
noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem effective_fixed_signed_duhamel (P : A) (W : ℝ→A)
    (hW : Continuous W) {c : ℝ} (hc : 0≤c) (hcap : ∀ s,‖W s‖≤c)
    (a b : ℝ) (right : Bool) :
    let E := effectiveOrderedEvolution right a W
    let F := fun s=>exp (s • P)
    let R := fun s=>W s-P
    E b=F (a-b)-(∫ t in a..b,if right then E t*R t*F (t-b) else F (t-b)*R t*E t) := by
  intro E F R
  have hR : Continuous R := hW.sub continuous_const
  have hFb : F (b-b)=1 := by simp [F]
  have hEa : E a=1 := effective_ordered_evolution_at_start right a W
  have hSum (t : ℝ) : P+R t=W t := by unfold R; abel
  have hDeriv := effective_ordered_evolution_deriv right a W hW hc hcap
  have hl (s : ℝ) : HasDerivAt (fun t : ℝ=>t-b) (1:ℝ) s := (hasDerivAt_id s).sub_const b
  have hFL (s : ℝ) : HasDerivAt (fun t=>F (t-b)) (F (s-b)*P) s := by
    simpa only [F,Function.comp_def,one_smul] using
      (hasDerivAt_exp_smul_const (𝕂:=ℝ) P (s-b)).scomp s (hl s)
  have hFR (s : ℝ) : HasDerivAt (fun t=>F (t-b)) (P*F (s-b)) s := by
    simpa only [F,Function.comp_def,one_smul] using
      (hasDerivAt_exp_smul_const' (𝕂:=ℝ) P (s-b)).scomp s (hl s)
  cases right
  · have hL := effective_flat_left_integrating_factor P R (fun t=>F (t-b)) E a b hR hFL
      (fun t=>by rw [hSum]; exact hDeriv t)
    simpa only [hFb,hEa,one_mul,mul_one,Bool.false_eq_true,ite_false] using hL
  · have hR := effective_flat_right_integrating_factor P R (fun t=>F (t-b)) E a b hR hFR
      (fun t=>by rw [hSum]; exact hDeriv t)
    simpa only [hFb,hEa,one_mul,mul_one,ite_true] using hR

#print axioms effective_fixed_signed_duhamel
end
end JSP960.TrueFourCycle
