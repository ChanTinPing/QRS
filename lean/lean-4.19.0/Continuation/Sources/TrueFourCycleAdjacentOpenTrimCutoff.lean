module

-- Source-only: at the short log-square truncation the exact trim multiplier is at most two.
public import TrueFourCycleAdjacentOpenTrimInflation
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Asymptotics
open scoped Topology
noncomputable section

theorem adjacent_open_short_trim_log_square {c η : ℝ} (hc : 0<c) (hη : 0<η) :
    ∀ᶠ n : ℝ in atTop,∀ L : ℕ,(L:ℝ)≤(Real.log n)^2 →
      ∀ ε : ℝ,0≤ε → ε≤c/n^η →
        (1+ε)^(Fintype.card (EffectivePathLifeKey L)-1)≤2 := by
  have hLim := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hη).tendsto_div_nhds_zero
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hSmall : 0<Real.log 2/(2*c) := by positivity
  filter_upwards [hLim.eventually_lt_const hSmall,eventually_ge_atTop (1:ℝ)] with n hN hn
  intro L hL ε hε hE
  have hn₀ : 0<n := zero_lt_one.trans_le hn
  have hR : 0<n^η := Real.rpow_pos_of_pos hn₀ _
  have hProd : (2*((L:ℝ)))*ε≤Real.log 2 := by
    have hlog : (Real.log n)^2/n^η≤Real.log 2/(2*c) := by
      simpa only [Real.rpow_two] using hN.le
    calc
      _≤(2*(Real.log n)^2)*(c/n^η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hE hε (by positivity)
      _=(2*c)*((Real.log n)^2/n^η) := by ring
      _≤(2*c)*(Real.log 2/(2*c)) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _=Real.log 2 := by field_simp [hc.ne']
  have hK : Fintype.card (EffectivePathLifeKey L)-1=2*L := by
    simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
    omega
  have hp : 0<1+ε := by positivity
  have hlog : Real.log (1+ε)≤ε := by
    have h := Real.log_le_sub_one_of_pos hp
    linarith only [h]
  have hL0 : 0<=(2*((L:ℝ))) := by positivity
  have hExp : (↑(2*L):ℝ)*Real.log (1+ε)≤Real.log 2 := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hlog hL0).trans hProd
  have H := Real.exp_le_exp.mpr hExp
  rw [Real.exp_natCast_mul,Real.exp_log hp,Real.exp_log (by norm_num : (0:ℝ)<2)] at H
  rwa [hK]

#print axioms adjacent_open_short_trim_log_square
end
end JSP960.TrueFourCycle
