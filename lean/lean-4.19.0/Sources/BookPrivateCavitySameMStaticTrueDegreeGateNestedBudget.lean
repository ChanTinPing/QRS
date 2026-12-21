module

public import BookPrivateCavitySameMStaticTrueDegreeGateTemporalBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateInitialAtZero
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

theorem degree_gate_exp_first_factorial_moment (A : Finset ℕ) (x : ℝ) (hx : 0≤x) :
    (∑ m∈A,(m:ℝ)*x^m/(Nat.factorial m:ℝ))≤x*Real.exp x := by
  have h : HasSum (fun m : ℕ => x^m/(Nat.factorial m:ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  let f (m : ℕ) := (m:ℝ)*x^m/(Nat.factorial m:ℝ)
  have hShift : HasSum (fun m=> f (m+1)) (x*Real.exp x) := by
    convert h.mul_left x using 1
    funext m
    dsimp [f]
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have hm : ((m+1:ℕ):ℝ)≠0 := by positivity
    have hm' : (Nat.factorial m:ℝ)≠0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    field_simp [hm,hm']
    ring
  have hSum : HasSum f (x*Real.exp x) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [f] using hShift
  rw [←hSum.tsum_eq]
  exact hSum.summable.sum_le_tsum A (fun m _=>by positivity)

/-- A nested line has only one ordered arm. Choosing one of its
positions for the inner mark costs 2S, while the missing second arm
gives the true h⁻¹ gain after normalization. -/
theorem degree_gate_nested_arm_h_gain (A : Finset ℕ) (h : ℝ) (hh : 0<h) :
    let S := degreeGateNormHorizon h
    (∑ m∈A,(m:ℝ)*(2*S)^m/(Nat.factorial m:ℝ))/Real.exp (4*S)≤
      (2*S)/(1+2*h) := by
  intro S
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have H := degree_gate_exp_first_factorial_moment A (2*S) (by positivity)
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have hE : Real.exp (2*S)=1+2*h := by
    dsimp [S,degreeGateNormHorizon]
    rw [show 2*(Real.log (1+2*h)/2)=Real.log (1+2*h) by ring,Real.exp_log (by positivity)]
  have hE2 : Real.exp (4*S)=(1+2*h)^2 := by
    rw [show 4*S=2*S+2*S by ring,Real.exp_add,hE,pow_two]
  rw [hE] at H
  rw [hE2]
  convert H using 1
  field_simp
  ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
