module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set intervalIntegral JSP960.BookPrivateCavity
open scoped Interval BigOperators Classical
noncomputable section

theorem degree_gate_fixed_fork_time (h : ℝ) (hh : 0<h) (m : ℕ) :
    (∑ k∈range (m+1),∑ l∈range (m-k+1),(2:ℝ)^m*h^m*
      degreeGateForkMass h l (m-k-l) k 1) ≤
    2*((4*degreeGateNormHorizon h)^m/(Nat.factorial m:ℝ)) := by
  let S := degreeGateNormHorizon h
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hM (m k l : ℕ) (hk : k∈range (m+1)) (hl : l∈range (m-k+1)) :
      (2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1 =
        ((m-k).choose l:ℝ)*(2:ℝ)^m*S^m/(Nat.factorial m:ℝ) := by
    have hK : k≤m := by have H := mem_range.mp hk; omega
    have hL : l≤m-k := by have H := mem_range.mp hl; omega
    rw [degree_gate_shared_trunk_fork_mass h hh l (m-k-l) k 1 (by norm_num)]
    have hLen : l+(m-k-l)=m-k := by omega
    rw [hLen,show k+(m-k)=m by omega]
    rw [show (2:ℝ)^m*h^m*(((m-k).choose l:ℝ)*degreeGateChainMass h m 1)=
      ((m-k).choose l:ℝ)*(2:ℝ)^m*(h^m*degreeGateChainMass h m 1) by ring,
      degree_gate_chain_normalized_one h hh m]
    ring
  have hSum (m : ℕ) :
      (∑ k∈range (m+1),∑ l∈range (m-k+1),
      (2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1) ≤
        2*((4*S)^m/(Nat.factorial m:ℝ)) := by
    have hInner (k : ℕ) (hk : k∈range (m+1)) :
        (∑ l∈range (m-k+1),(2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1) =
          ((2:ℝ)^k*(4:ℝ)^(m-k))*(S^m/(Nat.factorial m:ℝ)) := by
      rw [sum_congr rfl (fun l hl=>hM m k l hk hl)]
      calc
        _ = (∑ l∈range (m-k+1),((m-k).choose l:ℝ))*((2:ℝ)^m*S^m/(Nat.factorial m:ℝ)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro l _
          rw [←mul_div_assoc]
          ring
        _ = _ := by
          rw [←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
          have hK : k≤m := by have H := mem_range.mp hk; omega
          have hPow : (2:ℝ)^m=(2:ℝ)^k*(2:ℝ)^(m-k) := by rw [←pow_add,show k+(m-k)=m by omega]
          have hFour : (4:ℝ)^(m-k)=(2:ℝ)^(m-k)*(2:ℝ)^(m-k) := by
            rw [←mul_pow]
            norm_num
          rw [hPow,hFour]
          ring
    rw [sum_congr rfl hInner,←sum_mul]
    have H := mul_le_mul_of_nonneg_right (degree_gate_trunk_and_arms_budget m)
      (show 0≤S^m/(Nat.factorial m:ℝ) by positivity)
    exact H.trans_eq (by rw [mul_pow];ring)
  exact hSum m

theorem degree_gate_perturbed_fork_time_tail (h : ℝ) (hh : 0<h) (A : Finset ℕ)
    (J : ℕ) (hA : ∀ m∈A,J≤m)
    (ζ η : ℝ) (hζ : 0≤ζ) (hη : 0≤η)
    (hSmall : degreeGateNormHorizon h*(ζ+η+ζ*η)≤1) :
    ∑ m∈A,∑ k∈range (m+1),∑ l∈range (m-k+1),
      ((1+ζ)*(1+η))^m*((2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1)
        ≤ 4*(1/2:ℝ)^J*Real.exp 16*(1+2*h)^8 := by
  let S := degreeGateNormHorizon h
  let R := S*(1+ζ)*(1+η)
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hR : 0≤R := by dsimp [R]; positivity
  have hRS : R ≤ S+1 := by dsimp [R]; nlinarith only [hSmall]
  have hB : ∑ m∈A, (4*R)^m/(Nat.factorial m:ℝ) ≤ 2*(1/2:ℝ)^J*Real.exp (16*R) := by
    have H := degree_gate_two_arm_poly_tail A J 0 R hR hA
    simpa using H
  have hE : Real.exp (16*R)≤Real.exp 16*(1+2*h)^8 := by
    apply (Real.exp_le_exp.mpr (show 16*R≤16+16*S by linarith)).trans_eq
    rw [Real.exp_add]
    dsimp [S,degreeGateNormHorizon]
    rw [show 16*(Real.log (1+2*h)/2)=(8:ℕ)*Real.log (1+2*h) by push_cast; ring,
      Real.exp_natCast_mul,Real.exp_log (by positivity)]
  calc
    _ ≤ 2*∑ m∈A,(4*R)^m/(Nat.factorial m:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro m _
      simp only [←mul_sum]
      have hM := mul_le_mul_of_nonneg_left (degree_gate_fixed_fork_time h hh m)
        (show 0≤((1+ζ)*(1+η))^m by positivity)
      simp only [←mul_sum] at hM
      refine hM.trans_eq ?_
      have hR' : 4*R=(4*S)*((1+ζ)*(1+η)) := by dsimp [R]; ring
      have hRP : (4*R)^m=(4*degreeGateNormHorizon h)^m * ((1+ζ)*(1+η))^m := by
        change (4*R)^m=(4*S)^m * ((1+ζ)*(1+η))^m
        rw [hR',mul_pow]
      rw [hRP]
      ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤2)
      have H' := mul_le_mul_of_nonneg_left hE (show 0≤4*(1/2:ℝ)^J by positivity)
      linarith only [H,H']

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
