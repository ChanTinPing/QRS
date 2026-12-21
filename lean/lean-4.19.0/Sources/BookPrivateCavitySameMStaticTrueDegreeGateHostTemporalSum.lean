module

public import BookPrivateCavitySameMStaticTrueDegreeGateForkPool
public import BookPrivateCavitySameMStaticTrueDegreeGateTemporalPolyTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set intervalIntegral JSP960.BookPrivateCavity
open scoped Interval BigOperators Classical
noncomputable section

theorem degree_gate_perturbed_fork_time (h : ℝ) (hh : 0<h) (A : Finset ℕ)
    (ζ η : ℝ) (hζ : 0≤ζ) (hη : 0≤η)
    (hSmall : degreeGateNormHorizon h*(ζ+η+ζ*η)≤1) :
    ∑ m∈A,∑ k∈range (m+1),∑ l∈range (m-k+1),
      ((1+ζ)*(1+η))^m*((2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1)
        ≤ 2*Real.exp 4*(1+2*h)^2 := by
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
  let β := (1+ζ)*(1+η)
  have hβ : 0≤β := by dsimp [β]; positivity
  have hExp : Real.exp (4*S)=(1+2*h)^2 := by
    dsimp [S,degreeGateNormHorizon]
    rw [show 4*(Real.log (1+2*h)/2)=Real.log (1+2*h)+Real.log (1+2*h) by ring]
    rw [Real.exp_add,Real.exp_log (by positivity),pow_two]
  calc
    _ ≤ ∑ m∈A,2*((4*S*(1+ζ)*(1+η))^m/(Nat.factorial m:ℝ)) := by
      apply sum_le_sum
      intro m _
      simp only [←Finset.mul_sum]
      have hBound := hSum m
      simp only [←Finset.mul_sum] at hBound
      refine (mul_le_mul_of_nonneg_left hBound (pow_nonneg hβ m)).trans_eq ?_
      have hP : 4*S*(1+ζ)*(1+η)=β*(4*S) := by dsimp [β]; ring
      rw [hP,mul_pow β (4*S)]
      simp only [show β=(1+ζ)*(1+η) from rfl,mul_pow]
      ring
    _ = 2*∑ m∈A,(4*S*(1+ζ)*(1+η))^m/(Nat.factorial m:ℝ) := by rw [mul_sum]
    _ ≤ 2*(Real.exp 4*Real.exp (4*S)) := mul_le_mul_of_nonneg_left
      (degree_gate_perturbed_temporal_window A S ζ η hS hζ hη hSmall) (by norm_num)
    _ = _ := by rw [hExp]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
