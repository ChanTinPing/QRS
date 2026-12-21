module

public import Response.SATModel.CashBalance
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open SATSign (invValue)

theorem central_live : Alive (arm central trial) :=
  trial_alive.compound (pad_pos (rates_band central_rates)).le

theorem central_reciprocal : reciprocal (arm central trial) ≤ 16 := by
  have hr := rates_band central_rates
  have hd := (pad_pos hr).le
  have hh : reciprocal (arm central trial) = exp (central*(reciprocal trial-1)) :=
    (arm_inverse trial_alive hd).2
  rw [hh]
  have he : central*(reciprocal trial-1) ≤ log 2 + log 2 + log 2 + log 2 := by
    linarith only [mul_le_mul_of_nonneg_left pilot_cap.1 hd,hr.2,log_two_gt_d9]
  apply (Real.exp_le_exp.mpr he).trans
  rw [exp_add,exp_add,exp_add,Real.exp_log (by norm_num)]
  norm_num

set_option maxRecDepth 4096 in
theorem logarithmic_bound {s : UnitInterval} (hs : 0 < s.val) :
    ‖letter s‖ ≤ (100:ℝ) + invValue s / 2^96 := by
  have h : s.val ≤ 1-(1-s.val)*(1-s.val) := by
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr s.property.2) (sub_le_self _ s.property.1)]
  have hp : ‖letter s‖^2 ≤ -log s.val := by
    rw [letter_pos hs,←real_inner_self_eq_norm_sq,atom_inner,hitCost]
    exact neg_le_neg (Real.log_le_log hs h)
  have he := Real.log_le_sub_one_of_pos
    (div_pos (inv_pos.mpr hs) (show (0:ℝ)<2^96 by norm_num))
  rw [Real.log_div (by positivity) (by positivity),Real.log_inv,Real.log_pow] at he
  change _ ≤ (100:ℝ)+s.val⁻¹ / 2^96
  push_cast at he
  linarith only [hp,he,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
    sq_nonneg (‖letter s‖-1/2)]

theorem pay_nonneg (i : ℕ) : 0 ≤ pay i := by
  unfold pay
  positivity

theorem lower_monotone {g : UnitInterval → ℝ}
    (hi : Integrable g (arm central trial).toMeasure)
    (hp : ∀ s, 0 < s.val → 0 ≤ g s) :
    ∑ i ∈ range 861,pay i * g (position i) ≤ ∫ s,g s ∂(arm central trial).toMeasure := by
  have ht : ∀ i, Integrable (fun x => peg i x * g (position i)) (arm central trial).toMeasure :=
    fun i => (peg_int measurable_id i).mul_const _
  refine le_trans (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (pay_le i) (hp _ (position_pos i)))) ?_
  unfold point
  simp_rw [←integral_mul_const]
  rw [←integral_finsetSum _ (fun i _ => ht i)]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => ht i)) hi ?_
  filter_upwards [central_live.1] with s hs
  by_cases he : ∃ i ∈ range 861,s = position i
  · obtain ⟨i,hi',rfl⟩ := he
    simp [peg,position_inj.eq_iff,hi']
  · push Not at he
    refine (sum_eq_zero (fun i hi' => ?_)).trans_le (hp s hs)
    simp [peg,he i hi']


theorem remainder_fee (v : Space) :
    ⟪v,spectrum (arm central trial) - lowerArm⟫ ≤ ‖v‖ * 0.000000000000000002 := by
  let M := (arm central trial).toMeasure
  let Y (s : UnitInterval) := ‖v‖ * (100 + invValue s / 2^96)
  let X (s : UnitInterval) := ⟪v,letter s⟫
  have hY : Integrable Y M :=
    ((integrable_const (100:ℝ)).add (central_live.2.div_const _)).const_mul _
  have hX : Integrable X M := (innerSL ℝ v).integrable_comp central_live.letter
  have hp (s : UnitInterval) (hs : 0 < s.val) : 0 ≤ Y s - X s :=
    sub_nonneg.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm v (letter s)).trans
      (mul_le_mul_of_nonneg_left (logarithmic_bound hs) (norm_nonneg _))))
  have h := lower_monotone (hY.sub hX) hp
  have he : (∑ i ∈ range 861,pay i * X (position i)) = ⟪v,lowerArm⟫ := by
    simp only [lowerArm,inner_sum,real_inner_smul_right,X]
  have hx : (∫ s,X s ∂M) = ⟪v,spectrum (arm central trial)⟫ :=
    (inner_int central_live.letter v).symm
  have hy : (∫ s,Y s ∂M) = ‖v‖ * (100 + reciprocal (arm central trial)/2^96) := by
    unfold Y M
    rw [integral_const_mul,integral_add (integrable_const _) (central_live.2.div_const _),
      integral_const,probReal_univ,one_smul,integral_div]
    rfl
  have hl : (0.99999999999999999999:ℝ) * (‖v‖*100) ≤
      ∑ i ∈ range 861, pay i * Y (position i) := by
    apply (mul_le_mul_of_nonneg_right paid_balance.1 (mul_nonneg (norm_nonneg v) (by norm_num : (0:ℝ) ≤ 100))).trans
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (pay_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hi := position_pos i
    unfold invValue
    exact le_add_of_nonneg_right (div_nonneg (inv_nonneg.mpr hi.le) (by norm_num))
  change (∑ i ∈ range 861,pay i * (Y (position i) - X (position i))) ≤
      ∫ s,Y s - X s ∂M at h
  simp only [mul_sub,sum_sub_distrib,he,integral_sub hY hX,hy,hx] at h
  rw [inner_sub_right]
  linarith only [mul_le_mul_of_nonneg_left central_reciprocal (norm_nonneg v),hl,h,norm_nonneg v]

theorem omission : ‖spectrum (arm central trial) - lowerArm‖ ≤ 0.000000000000000002 := by
  have h := remainder_fee (spectrum (arm central trial) - lowerArm)
  rw [real_inner_self_eq_norm_sq,sq] at h
  rcases (norm_nonneg (spectrum (arm central trial) - lowerArm)).eq_or_lt with he|he
  · rw [←he]; norm_num
  exact (mul_le_mul_iff_right₀ he).mp h

#print axioms omission
end Response.SATModel.Field.Mesh
