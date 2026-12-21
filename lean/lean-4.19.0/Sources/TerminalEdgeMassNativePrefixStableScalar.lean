module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Filter
open scoped Topology
noncomputable section

theorem degree_gate_scalar_damped_one_sided (z F : ℝ→ℝ) (S E : ℝ) (hS : 0≤S)
    (hC : ContinuousOn z (Set.Icc 0 S)) (h0 : z 0≤E/2)
    (hD : ∀ t∈Set.Ioo 0 S,HasDerivAt z (-2*z t+F t) t)
    (hF : ∀ t∈Set.Ioo 0 S,F t≤E) :
    ∀ t∈Set.Icc 0 S,z t≤E/2 := by
  let W (t : ℝ) := Real.exp (2*t)*(z t-E/2)
  have hW : ContinuousOn W (Set.Icc 0 S) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul (hC.sub continuous_const.continuousOn)
  have hP (t : ℝ) (ht : t∈Set.Ioo 0 S) :
      HasDerivAt W (Real.exp (2*t)*(F t-E)) t := by
    have he : HasDerivAt (fun x : ℝ=>Real.exp (2*x)) (Real.exp (2*t)*2) t := by
      simpa only [mul_one,smul_eq_mul,mul_comm (2:ℝ) (Real.exp (2*t))] using (Real.hasDerivAt_exp (2*t)).scomp t ((hasDerivAt_id t).const_mul 2)
    convert he.mul ((hD t ht).sub_const (E/2)) using 1
    ring
  have HW : AntitoneOn W (Set.Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 S) hW
    · rw [interior_Icc]
      exact fun t ht=>(hP t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hP t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hF t ht))
  intro t ht
  have H := HW (show (0:ℝ)∈Set.Icc 0 S from ⟨le_rfl,hS⟩) ht ht.1
  have H₀ : W 0≤0 := by
    simp only [W,mul_zero,Real.exp_zero,one_mul,sub_nonpos]
    exact h0
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (H.trans H₀) (Real.exp_pos _))

theorem degree_gate_scalar_damped_symmetric (z F : ℝ→ℝ) (S E : ℝ) (hS : 0≤S) (hE : 0≤E)
    (hC : ContinuousOn z (Set.Icc 0 S)) (h0 : z 0=0)
    (hD : ∀ t∈Set.Ioo 0 S,HasDerivAt z (-2*z t+F t) t)
    (hF : ∀ t∈Set.Ioo 0 S,|F t|≤E) :
    ∀ t∈Set.Icc 0 S,|z t|≤E/2 := by
  have h₁ := degree_gate_scalar_damped_one_sided z F S E hS hC (by rw [h0]; positivity) hD
    (fun t ht=>(le_abs_self (F t)).trans (hF t ht))
  have h₂ := degree_gate_scalar_damped_one_sided (fun t=>-z t) (fun t=>-F t) S E hS hC.neg
    (by change -z 0≤E/2; rw [h0,neg_zero]; positivity) (fun t ht=>by convert (hD t ht).neg using 1; ring)
    (fun t ht=>(neg_le_abs (F t)).trans (hF t ht))
  exact fun t ht=>abs_le.mpr ⟨(neg_le).mp (h₂ t ht),h₁ t ht⟩

#print axioms degree_gate_scalar_damped_symmetric
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
