module

public import Response.SATModel.Cost1593
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

variable {P : Law}

theorem small_charge (hp : P ∈ Box) (j : ℕ) (hj : j < 1593) :
    (moment P (j+1) ^ 2 - hit trial (j+1)) ^ 2 / ((j:ℝ)+1) ≤
    (fee (j+1):ℝ)/10^40 := by
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _))
    (tick_gap (j+1) (by omega) hp) 2
  rw [mul_pow,sq_abs,←pow_mul] at h
  have hf : ((tickGap (j+1))^2:ℕ) ≤ (j+1)*fee (j+1) :=
    (Nat.lt_mul_div_succ _ (Nat.succ_pos j)).le
  have hf' : (tickGap (j+1):ℝ)^2 ≤ ((j:ℝ)+1)*(fee (j+1):ℝ) := by exact_mod_cast hf
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [mul_comm _ (10^40),mul_comm (fee _ : ℝ)]
  exact h.trans hf'

theorem charges (hp : P ∈ Box) (n : ℕ) (hn : n ≤ 1593) :
    ∑ i ∈ range n,(moment P (i+1)^2 - hit trial (i+1))^2/((i:ℝ)+1) ≤
    (fullBill n:ℝ)/10^40 := by
  induction n with
  | zero => simp [fullBill]
  | succ n ih =>
    rw [sum_range_succ,fullBill,Nat.cast_add,add_div]
    exact add_le_add (ih (by omega)) (small_charge hp n hn)

theorem interior : Interior := by
  intro P hp
  have ha : (fullBill 1593:ℝ) ≤ 106^2*10^24 := by exact_mod_cast full_test
  have hb : (ticks 1593:ℝ) + 3 ≤ 4*10^11 := by exact_mod_cast final_tick
  have hx : moment P 1593 ≤ 0.000056 := by
    have h := (endpoints hp (r := (1593,521564,559642)) (by decide +kernel)).2
    norm_num at h
    linarith only [h]
  have hy : hit trial 1593 ≤ 0.000000004 := by
    have h := (tick_below 1593 (by decide)).cost
    linarith only [hb,h]
  have h₁ := pow_le_pow_left₀ (moment_mem _ _).1 hx 3
  have h₂ := pow_le_pow_left₀ (hit_mem _ _).1 hy 2
  apply le_of_sq_le_sq _ (by norm_num)
  have h := weighted_all hp.2 (j:=1593) (by decide) (charges hp 1593 le_rfl)
  rw [Nat.cast_ofNat] at h
  refine h.trans ?_
  exact (add_le_add (div_le_div_of_nonneg_right ha (by norm_num))
    (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤5))
      (div_le_div_of_nonneg_right h₂ (by norm_num))) (by norm_num))).trans (by norm_num)

#print axioms interior
end Response.SATModel.Field.Mesh
