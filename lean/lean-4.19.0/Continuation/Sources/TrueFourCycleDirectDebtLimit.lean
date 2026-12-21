module

public import TrueFourCycleDirectNuisancePrice
public import TrueFourCycleDirectCleanRate
public import TrueFourCycleNonincidentActualMarkov
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly Filter
open scoped BigOperators Topology Classical
noncomputable section

def nativeDirectGoodMean (d : ∀ n,PrefixTrace (lowerCommonSteps n)→ℝ) (n : ℕ) : ℝ :=
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  ∑ h∈Q.outcomes,Q.weight h*(if traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h then d n h else 0)

theorem native_direct_debt_from_mean
    (d : ∀ n,PrefixTrace (lowerCommonSteps n)→ℝ) (ε : ℝ) (hε : 0<ε)
    (hD : ∀ n h,0≤d n h)
    (hRate : Tendsto (fun n=>nativeDirectGoodMean d n/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<d n h))) atTop (𝓝 0) := by
  classical
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hBad := (tendsto_rpow_neg_atTop (show 0<(1:ℝ) by norm_num)).comp hCast
  have hR : Tendsto (fun n : ℕ=>(n:ℝ)^(-1:ℝ)+
      (nativeDirectGoodMean d n/(n:ℝ)^(3/2:ℝ))/ε) atTop (𝓝 0) := by
    simpa using hBad.add (hRate.div_const ε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
  · apply Filter.Eventually.of_forall
    intro n
    unfold prob
    exact Finset.sum_nonneg (fun h hh=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [eventual_nonincident_bad_prefix_cost 1 (by norm_num),
      eventually_ge_atTop (1:ℕ)] with n hBad hn
    let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
    let g : PrefixTrace (lowerCommonSteps n) → Prop :=
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n)
    let b := ε*(n:ℝ)^(3/2:ℝ)
    have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hB : 0<b := mul_pos hε (Real.rpow_pos_of_pos hN _)
    refine (guarded_nonincident_finite_markov Q g (d n) b hB (fun h _=>hD n h)).trans ?_
    change _ ≤ (n:ℝ)^(-1:ℝ)+(nativeDirectGoodMean d n/(n:ℝ)^(3/2:ℝ))/ε
    apply add_le_add hBad
    unfold nativeDirectGoodMean b
    rw [div_div,mul_comm ε]

/-- Late-window output scale. No change of density is implicit: the
center remains the actual p*, with its n^-1/2 envelope used only on
absent cells. Each of the three mechanisms can be priced separately. -/
theorem native_direct_debt_from_explicit_rates
    (d : ∀ n,PrefixTrace (lowerCommonSteps n)→ℝ) (C ε : ℝ) (hε : 0<ε)
    (hD : ∀ n h,0≤d n h)
    (hRate : ∀ᶠ n : ℕ in atTop, nativeDirectGoodMean d n ≤
      C*((n:ℝ)^(3/2-1/10000000000:ℝ)*Real.log (3*(n:ℝ))+
        (n:ℝ)^(71/50:ℝ)+(n:ℝ)^(21/20:ℝ)+(n:ℝ)^(-12:ℝ))) :
    Tendsto (fun n : ℕ=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<d n h))) atTop (𝓝 0) := by
  classical
  apply native_direct_debt_from_mean d ε hε hD
  have hc : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let a := (1:ℝ)/10000000000
  have ha : 0<a := by norm_num [a]
  have hLog0 := ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero).comp hc
  have hPow := (tendsto_rpow_neg_atTop ha).comp hc
  have hLog : Tendsto (fun n : ℕ=>(n:ℝ)^(-(1:ℝ)/10000000000)*Real.log (3*(n:ℝ))) atTop (𝓝 0) := by
    have hh := (hPow.const_mul (Real.log 3)).add hLog0
    simp only [mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    change Real.log 3*(n:ℝ)^(-a)+Real.log (n:ℝ)/(n:ℝ)^a=
      (n:ℝ)^(-(1:ℝ)/10000000000)*Real.log (3*(n:ℝ))
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hN.ne',
      div_eq_mul_inv,←Real.rpow_neg hN.le]
    dsimp only [a]; ring
  have h1 := (tendsto_rpow_neg_atTop (show 0<(2/25:ℝ) by norm_num)).comp hc
  have h2 := (tendsto_rpow_neg_atTop (show 0<(9/20:ℝ) by norm_num)).comp hc
  have h3 := (tendsto_rpow_neg_atTop (show 0<(27/2:ℝ) by norm_num)).comp hc
  have hUp : Tendsto (fun n : ℕ=> C*((n:ℝ)^(-(1:ℝ)/10000000000)*Real.log (3*(n:ℝ))+
      (n:ℝ)^(-2/25:ℝ)+(n:ℝ)^(-9/20:ℝ)+(n:ℝ)^(-27/2:ℝ))) atTop (𝓝 0) := by
    convert (((hLog.add h1).add h2).add h3).const_mul C using 1 <;> norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Filter.Eventually.of_forall fun n=>div_nonneg
      (Finset.sum_nonneg fun h hh=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
        (by split; exact hD _ _; exact le_rfl)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [hRate,eventually_ge_atTop (1:ℕ)] with n hS hn
    have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    refine (div_le_div_of_nonneg_right hS (Real.rpow_nonneg hN.le _)).trans_eq ?_
    rw [mul_div_assoc,add_div,add_div,add_div,mul_div_right_comm,←Real.rpow_sub hN,
      ←Real.rpow_sub hN,←Real.rpow_sub hN,←Real.rpow_sub hN]
    norm_num

end
end JSP960.TrueFourCycle
