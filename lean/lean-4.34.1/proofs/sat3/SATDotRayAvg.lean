module

public import SATDotRayFee
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Pack Finset
set_option exponentiation.threshold 2000
set_option maxHeartbeats 700000

def armWord (i : Arms.Idx) := Arms.wt i * K58 / Arms.scale^2

noncomputable section
theorem arm_close (i : Arms.Idx) : Close (armWord i) (Arms.w i) 1 := by
  have h := ratio_floor (Arms.wt i) (pow_pos Arms.scale_pos 2)
  rw [Nat.cast_pow] at h
  exact h

theorem average {f : Arms.Idx → ℝ} {x : Arms.Idx → ℕ}
    (hb : ∀ i, (x i:ℝ)/K58^2 ≤ 4)
    (he : ∀ i, f i - (x i:ℝ)/K58^2 ≤ 990119/K58) :
    (∑ i, Arms.w i * f i) ≤
      (((∑ i, armWord i * x i) + 2^20*K58^2 : ℕ):ℝ) / K58^3 := by
  have point (i : Arms.Idx) : Arms.w i * f i - ((armWord i*x i : ℕ):ℝ)/K58^3 ≤
      Arms.w i * (990119/K58) + 1/K58*4 := by
    have h₁ := mul_le_mul_of_nonneg_left (he i) (Arms.w_nonneg i)
    have h₂ := mul_le_mul (arm_close i).hi (hb i) (by positivity) (by positivity)
    rw [Nat.cast_mul,show (K58:ℝ)^3=K58*K58^2 by ring,←div_mul_div_comm]
    unfold des at h₂
    linarith only [h₁,h₂]
  have h := sum_le_sum (s:=univ) (fun i _ => point i)
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,Arms.w_mass,one_mul,sum_const,
    card_univ,nsmul_eq_mul,←sum_div] at h
  have hh : Fintype.card Arms.Idx = 3844 := by
    rw [Fintype.card_prod,Fintype.card_fin]
  rw [hh] at h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sum,add_div]
  suffices (990119:ℝ)/K58 + (3844:ℕ)*(1/(K58:ℝ)*4) ≤
      ((2:ℕ):ℝ)^20*K58^2/(K58:ℝ)^3 by linarith only [h,this]
  have hk := K_pos
  field_simp
  norm_num

theorem low_average {p q : ℕ → ℕ} (hp : Cheap 98 p) (hq : Cheap 27 q)
    (hmon : ∀ i < 26, q 26 ≤ q i) {s t : ℕ} (hs : s ≤ 97) (ht : t ≤ 26) :
    (∑ i, Arms.w i * ExactFee p q (actA i (s+1)) (actB i t)) ≤
      (((∑ i, armWord i * atomFee p q (chainA i s) (chainB i t)) + 2^20*K58^2 : ℕ):ℝ)
         / K58^3 := by
  refine average (fun i => fee_bound hp hq hmon (leftBudget i hs) (rightBudget i ht)) ?_
  intro i
  have h := fee_error hp hq (leftBudget i hs) (rightBudget i ht) (by positivity) (by positivity)
  linarith only [h]

#print axioms average
#print axioms low_average
end
end Response.SATSign.Middle.NorthFinite.Atom.Markov

