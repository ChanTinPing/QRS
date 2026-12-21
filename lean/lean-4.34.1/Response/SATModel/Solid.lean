module

public import Response.SATModel.TailCost
public import Response.SATModel.UnitBound
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem harmonic (l : ℕ) :
    ∑ i ∈ range (2^l), (1:ℝ)/((i:ℝ)+1) ≤ (l:ℝ)+1 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    have hp : (0:ℝ) < ((2^l:ℕ):ℝ) := by positivity
    have he : ∑ i ∈ range (2^l),(1:ℝ)/(((2^l+i:ℕ):ℝ)+1) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ range (2^l),(1:ℝ)/((2^l:ℕ):ℝ) := by
          apply sum_le_sum
          intro i _
          apply div_le_div_of_nonneg_left (by norm_num) hp
          rw [Nat.cast_add]; linarith [Nat.cast_nonneg (α:=ℝ) i]
        _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul,one_div,mul_inv_cancel₀ hp.ne']
    exact add_le_add ih he

theorem band_estimate :
    ∑ i ∈ range 65536,(moment (updateLaw surrogate) (i+1)^2-hit trial (i+1))^2 /
      ((i:ℝ)+1) ≤ 17 * 0.00000000000754^2 := by
  calc
    _ ≤ ∑ i ∈ range 65536, 0.00000000000754^2 * (1/((i:ℝ)+1)) := by
      apply sum_le_sum
      intro i hi
      rw [←mul_div_assoc, mul_one]
      have he := full_residual (i+1) (mem_range.mp hi)
      rw [hit_warning surrogate_cap.1] at he
      rw [←sq_abs]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he 2) (by positivity)
    _ ≤ _ := by
      rw [←mul_sum,mul_comm 17]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simpa only [show 2^16=65536 by rfl,Nat.cast_ofNat,show (16:ℝ)+1=17 by norm_num] using harmonic 16

theorem end_samples :
    moment (updateLaw surrogate) 65536 ≤ 0.00000011 ∧ hit trial 65536 ≤ 0.0000000000017 := by
  have a := (actual_read (t:=10) le_rfl (k:=64) (by decide)).cost
  have b := (trial_read (t:=10) le_rfl (k:=64) (by decide)).cost
  have h₁ : (baseNum 10 64:ℝ)*10^9 ≤ 108*(bmass 64:ℝ) := by exact_mod_cast rim.1
  have h₂ : (cellNum 10 64:ℝ)*10^14 ≤ 169*(bmass 64:ℝ) := by exact_mod_cast rim.2
  have he : (0:ℝ)<bmass 64 := by exact_mod_cast bmass_pos 64
  have x : (baseNum 10 64:ℝ)/bmass 64 ≤ 0.000000108 :=
    (div_le_iff₀ he).mpr (by linarith only [h₁])
  have y : (cellNum 10 64:ℝ)/bmass 64 ≤ 0.00000000000169 :=
    (div_le_iff₀ he).mpr (by linarith only [h₂])
  rw [show (2:ℕ)^10*64=65536 by rfl] at a b
  exact ⟨by linarith only [a,x],by linarith only [b,y]⟩

theorem solid :
    ‖spectrum (warning (updateLaw surrogate))-spectrum trial‖ ≤ 0.000000000033 := by
  apply le_of_sq_le_sq _ (by norm_num)
  have h := weighted_all surrogate_cap (j:=65536) (by decide) band_estimate
  have h₁ := pow_le_pow_left₀ (moment_mem _ _).1 end_samples.1 3
  have h₂ := pow_le_pow_left₀ (hit_mem _ _).1 end_samples.2 2
  rw [Nat.cast_ofNat] at h
  exact h.trans ((add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤5))
    (div_le_div_of_nonneg_right h₂ (by norm_num))) (by norm_num))).trans (by norm_num))

#print axioms solid
end Response.SATModel.Field.Mesh
