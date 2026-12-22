module

public import BookPrivateCavitySameMStaticTrueDegreeGateTemporalBudget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section

theorem degree_gate_perturbed_temporal_window (A : Finset ℕ) (S ζ η : ℝ)
    (hS : 0≤S) (hζ : 0≤ζ) (hη : 0≤η) (hSmall : S*(ζ+η+ζ*η)≤1) :
    (∑ m∈A,(4*S*(1+ζ)*(1+η))^m/(Nat.factorial m:ℝ))≤
      Real.exp 4*Real.exp (4*S) := by
  let R := S*(1+ζ)*(1+η)
  have hR : 0≤R := by dsimp [R]; positivity
  have hLe : R≤S+1 := by dsimp [R]; nlinarith only [hSmall]
  have hE := degree_gate_exponential_window_sum A R hR
  have hEq : 4*R=4*S*(1+ζ)*(1+η) := by dsimp [R]; ring
  rw [←hEq]
  apply hE.trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hLe]

theorem degree_gate_poly_position_exponential_cap (k m : ℕ) :
    ((m:ℝ)+1)^k ≤
      (2*(Nat.factorial k:ℝ)/(Real.log 2)^k)*(2:ℝ)^m := by
  let x := ((m:ℝ)+1)*Real.log 2
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0≤x := by dsimp [x]; positivity
  have hE : HasSum (fun m : ℕ=>x^m/(Nat.factorial m:ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hc := hE.summable.sum_le_tsum ({k}:Finset ℕ) (fun j _=>by positivity)
  rw [sum_singleton,hE.tsum_eq] at hc
  have hFact : 0<(Nat.factorial k:ℝ) := by positivity
  have hlPos : 0<(Real.log 2)^k := by positivity
  have hExp : Real.exp x=2*(2:ℝ)^m := by
    dsimp [x]
    rw [add_mul,Real.exp_add,_root_.Real.exp_natCast_mul,one_mul]
    simp only [Real.exp_log (by norm_num : 0<(2:ℝ)), mul_comm]
  rw [hExp] at hc
  unfold x at hc
  rw [mul_pow,div_le_iff₀ hFact] at hc
  have hh : ((m:ℝ)+1)^k≤(2*(2:ℝ)^m*(Nat.factorial k:ℝ))/(Real.log 2)^k :=
    (le_div_iff₀ hlPos).mpr hc
  exact hh.trans_eq (by ring)

theorem degree_gate_two_arm_poly_tail (A : Finset ℕ) (L k : ℕ) (S : ℝ) (hS : 0≤S)
    (hA : ∀ m∈A,L≤m) :
    (∑ m∈A,((m:ℝ)+1)^k*((4*S)^m/(Nat.factorial m:ℝ)))≤
      (2*(Nat.factorial k:ℝ)/(Real.log 2)^k)*(1/2:ℝ)^L*Real.exp (16*S) := by
  let c := 2*(Nat.factorial k:ℝ)/(Real.log 2)^k
  have hc : 0≤c := by
    have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
    dsimp [c]
    positivity
  calc
    _ ≤ ∑ m∈A,(c*(2:ℝ)^m)*((4*S)^m/(Nat.factorial m:ℝ)) :=
      sum_le_sum (fun m _=>mul_le_mul_of_nonneg_right (degree_gate_poly_position_exponential_cap k m) (by positivity))
    _ = c*∑ m∈A,(4*(2*S))^m/(Nat.factorial m:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      rw [←mul_div_assoc,←mul_div_assoc,mul_assoc,←mul_pow]
      ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left (degree_gate_two_arm_tail A L (2*S) (by positivity) hA) hc
      convert H using 1; dsimp [c]; ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
