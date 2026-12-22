module

-- Source-only: move the all-length multiplicative trim loss into each positive letter rate.
public import TrueFourCycleAdjacentOpenTrimScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped Classical
noncomputable section

/-- There are 2L+1 physical port positions and at most two independent
copies. The exact correction can be put on the individual moves
before summing the length distribution. -/
theorem adjacent_open_trim_split_per_letter (L : ℕ) (ε : ℝ) :
    ((1+ε)^Fintype.card (EffectivePathLifeKey L))^2=
      (1+ε)^2*((1+ε)^4)^L := by
  simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin,←pow_mul,←pow_add]
  congr 1
  omega

/-- A near-one ordinary coefficient remains near one after paying the
color-independent lifetime deletion correction for each moving letter. -/
theorem adjacent_open_trim_inflated_rate {b ε : ℝ}
    (hb : 1≤b) (hε : 0≤ε) (hSmall : 4*ε≤Real.log 2) :
    1≤b*(1+ε)^4 ∧ b*(1+ε)^4-1≤2*(b-1)+8*ε := by
  let q := (1+ε)^4
  have hq : 1≤q := one_le_pow₀ (by linarith only [hε])
  have hq₂ : q≤2 := by
    have Hp : 0<1+ε := by positivity
    have H := Real.log_le_sub_one_of_pos Hp
    have hLog : 4*Real.log (1+ε)≤Real.log 2 := by linarith only [H,hSmall]
    have hExp := Real.exp_le_exp.mpr hLog
    rw [show (4*Real.log (1+ε)) = (4:ℕ)*Real.log (1+ε) by norm_num,
      Real.exp_natCast_mul,Real.exp_log Hp,Real.exp_log (by norm_num : (0:ℝ)<2)] at hExp
    exact hExp
  have hDiff : q-1≤8*ε := by
    exact (adjacent_port_power_sub_one 4 hε).trans
      ((mul_le_mul_of_nonneg_left hq₂ (by positivity)).trans_eq (by ring))
  refine ⟨one_le_mul_of_one_le_of_one_le hb hq,?_⟩
  have hA : (b-1)*q≤2*(b-1) :=
    (mul_le_mul_of_nonneg_left hq₂ (sub_nonneg.mpr hb)).trans_eq (mul_comm _ _)
  change b*q-1≤2*(b-1)+8*ε
  linarith only [hA,hDiff]

/-- Any retained rectangle of ordered lengths after trim substitution
uses the inflated rate, whose positive exponential correction is small
on the entire observation interval. -/
theorem adjacent_open_trim_inflated_exp {b ε U : ℝ}
    (hb : 1≤b) (hε : 0≤ε) (hU : 0≤U) (hSmall : 4*ε≤Real.log 2)
    (hRate : (2*(b-1)+8*ε)*U≤Real.log 2) :
    Real.exp ((b*(1+ε)^4)*U)≤2*Real.exp U := by
  have h := mul_le_mul_of_nonneg_right (adjacent_open_trim_inflated_rate hb hε hSmall).2 hU
  rw [←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [h,hRate])

#print axioms adjacent_open_trim_split_per_letter
#print axioms adjacent_open_trim_inflated_exp
end
end JSP960.TrueFourCycle
