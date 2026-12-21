module

-- Source only. Shifted log-square denominator pays the finite-tail prefactors.
public import TrueFourCycleAdjacentOpenExactLogSquareCut
public import TrueFourCycleAdjacentOpenPositiveLengthTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology
noncomputable section

theorem eventually_adjacent_open_shifted_log_square_tail (A B C : ℝ) (_hC : 0≤C) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*Real.exp (A*Real.log (n:ℝ)) /
      (2:ℝ)^(adjacentOpenNativeLongStart n-d)≤(n:ℝ)^(-B) := by
  have hLog := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1+(d:ℝ)))
  have hScale := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (C*(2:ℝ)^d)
  filter_upwards [adjacent_open_length_tail_arbitrary_power (A+1) B,hLog,hScale,
    eventually_ge_atTop (1:ℕ)] with n hTail hLog hC' hn
  let M := adjacentOpenNativeLongStart n
  have hN₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hN : (0:ℝ)<n := zero_lt_one.trans_le hN₁
  have hm : (Real.log (n:ℝ))^2≤(M:ℝ) := Nat.le_ceil _
  have hd : (d:ℝ)≤Real.log (n:ℝ) := by linarith only [hLog]
  have hLog1 : (1:ℝ)≤Real.log (n:ℝ) := by linarith only [hLog,(Nat.cast_nonneg d : (0:ℝ)≤d)]
  have hSquare : Real.log (n:ℝ)≤(Real.log (n:ℝ))^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (zero_le_one.trans hLog1) hLog1
  have hDM : d≤M := by
    have H : (d:ℝ)≤(M:ℝ) := hd.trans (hSquare.trans hm)
    exact_mod_cast H
  have hEq : (2:ℝ)^M=(2:ℝ)^(M-d)*(2:ℝ)^d := by rw [←pow_add,Nat.sub_add_cancel hDM]
  change C*Real.exp (A*Real.log (n:ℝ))/(2:ℝ)^(M-d)≤_
  calc
    _ = (C*(2:ℝ)^d)*Real.exp (A*Real.log (n:ℝ))/(2:ℝ)^M := by
      rw [hEq]
      field_simp
      ring
    _ ≤ (n:ℝ)*Real.exp (A*Real.log (n:ℝ))/(2:ℝ)^M :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC' (Real.exp_nonneg _)) (by positivity)
    _ = Real.exp ((A+1)*Real.log (n:ℝ))/(2:ℝ)^M := by
      rw [add_mul,one_mul,Real.exp_add,Real.exp_log hN,mul_comm]
    _ ≤ _ := hTail M hm

#print axioms eventually_adjacent_open_shifted_log_square_tail
end
end JSP960.TrueFourCycle
