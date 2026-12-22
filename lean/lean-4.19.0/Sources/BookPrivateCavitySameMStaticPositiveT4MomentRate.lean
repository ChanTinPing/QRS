module

public import BookPrivateCavitySameMStaticPositiveT4ChooseRate
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped Topology
noncomputable section

theorem t4_normalization_remainders (n : ℕ) (hn : 2≤n) :
    let t := t4FixedRateT n
    let μ := t4MeanScale n
    let M : ℝ := n.choose 2
    (0<μ ∧ 0<M ∧ 0≤t ∧ t≤1) ∧ μ⁻¹≤4*t ∧ (μ⁻¹)^2≤16*t ∧ M⁻¹≤4*t ∧ M/μ^4≤256*t := by
  dsimp only
  let t := t4FixedRateT n
  let μ := t4MeanScale n
  let M : ℝ := n.choose 2
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hn1 : 1≤(n:ℝ) := by linarith
  have hμ := t4MeanScale_lower n hn
  have hμ0 : 0<μ := lt_of_lt_of_le (by positivity) hμ
  have hM0 : 0<M := by dsimp [M]; exact_mod_cast Nat.choose_pos hn
  have hM : μ≤M := by
    unfold μ t4MeanScale t4Nominal
    apply mul_le_of_le_one_right hM0.le
    apply inv_le_one_of_one_le₀
    have hS := Real.sq_sqrt (show 0≤2*(n:ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg (2*(n:ℝ))]
  have h1 : 0≤t := by unfold t t4FixedRateT; positivity
  have ht1 : t≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [t4_rate_constants.1])
  have hInv : (n:ℝ)⁻¹≤t := by
    rw [←Real.rpow_one (n:ℝ),←Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [t4FixedRateA,canonicalBFLGamma,canonicalBFLM])
  have hInvμ : μ⁻¹≤4*(n:ℝ)⁻¹ := by
    have hh := inv_anti₀ (show 0<(n:ℝ)/4 by positivity) hμ
    convert hh using 1
    field_simp
  have hInvM := (inv_anti₀ hμ0 hM).trans (hInvμ.trans (mul_le_mul_of_nonneg_left hInv (by norm_num)))
  have hPow : ((n:ℝ)⁻¹)^2≤t := (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hn1)
    (by decide : (2:ℕ)≠0)).trans hInv
  have hPowμ : (μ⁻¹)^2≤16*t := by
    refine (pow_le_pow_left₀ (by positivity : 0≤μ⁻¹) hInvμ 2).trans ?_
    rw [mul_pow]
    convert mul_le_mul_of_nonneg_left hPow (show 0≤(4:ℝ)^2 by norm_num) using 1
    norm_num
  have hM2 : M≤(n:ℝ)^2 := by dsimp [M]; exact_mod_cast Nat.choose_le_pow n 2
  have h4 : M/μ^4≤256*t := calc
    _ ≤ (n:ℝ)^2 / ((n:ℝ)/4)^4 :=
      div_le_div₀ (by positivity) hM2 (by positivity) (pow_le_pow_left₀ (by positivity) hμ 4)
    _ = 256*((n:ℝ)⁻¹)^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by norm_num)
  exact ⟨⟨hμ0,hM0,h1,ht1⟩,hInvμ.trans (mul_le_mul_of_nonneg_left hInv (by norm_num)),hPowμ,hInvM,h4⟩

def t4MomentC1 : ℝ := t4FixedLowerC 2 4+4
def t4MomentC2 : ℝ := 256+112*(1+t4FixedUpperC 2 4)+24*(1+t4FixedUpperC 3 6)+t4FixedUpperC 4 8

theorem t4_moment_lower_rate :
    ∀ᶠ n : ℕ in atTop,
      1-t4MomentC1*t4FixedRateT n ≤
        mean (t4RankN n) (fun r=>((t4CountEdges n r:ℝ)/t4MeanScale n)^2) := by
  filter_upwards [t4_choose_two_probability_lower_rate,eventually_ge_atTop (2:ℕ)] with n he hn
  let t := t4FixedRateT n
  let μ := t4MeanScale n
  let M : ℝ := n.choose 2
  let C := t4FixedLowerC 2 4
  have hR := t4_normalization_remainders n hn
  rcases hR with ⟨⟨hμ0,hM0,ht0,ht1⟩,_,_,hInvM,_⟩
  have hC0 : 0≤C := by unfold C t4FixedLowerC t4FixedRateK t4CutErrorConstant; positivity
  have hL : 1-(C+4)*t≤(1-M⁻¹)*(1-C*t) := by
    have hP := mul_nonneg (inv_nonneg.mpr hM0.le) (mul_nonneg hC0 ht0)
    nlinarith only [hInvM,hP]
  rw [t4_count_mean_pow_div]
  apply (le_div_iff₀ (pow_pos hμ0 _)).mpr
  have hL' := mul_le_mul_of_nonneg_right hL (sq_nonneg μ)
  have hEq : (1-M⁻¹)*(1-C*t)*μ^2 =
      2*(((n.choose 2).choose 2:ℝ)*((1-C*t)*(t4Nominal n)^2)) := by
    rw [Nat.cast_choose_two]
    change (1-M⁻¹)*(1-C*t)*(M*t4Nominal n)^2=2*((M*(M-1)/2)*((1-C*t)*(t4Nominal n)^2))
    field_simp [show M≠0 from hM0.ne']
  rw [hEq] at hL'
  exact hL'.trans ((mul_le_mul_of_nonneg_left he (by norm_num : 0≤(2:ℝ))).trans (t4_count_moment_two_lower n))
theorem t4_fixed_upper_constant_nonneg (k v : ℕ) : 0≤t4FixedUpperC k v := by
  unfold t4FixedUpperC t4FixedRateK t4CutErrorConstant
  have h : 0≤(4:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  positivity

theorem t4_moment_upper_rate :
    ∀ᶠ n : ℕ in atTop,
      mean (t4RankN n) (fun r=>((t4CountEdges n r:ℝ)/t4MeanScale n)^4) ≤
        1+t4MomentC2*t4FixedRateT n := by
  filter_upwards [t4_choose_scaled_upper_rate 2 (by decide) (by decide),
    t4_choose_scaled_upper_rate 3 (by decide) (by decide),
    t4_choose_scaled_upper_rate 4 (by decide) (by decide),
    eventually_ge_atTop (2:ℕ)] with n e2 e3 e4 hn
  let t := t4FixedRateT n
  let μ := t4MeanScale n
  let M : ℝ := n.choose 2
  let c2 := t4FixedUpperC 2 4
  let c3 := t4FixedUpperC 3 6
  let c4 := t4FixedUpperC 4 8
  have hR := t4_normalization_remainders n hn
  rcases hR with ⟨⟨hμ0,hM0,ht0,ht1⟩,hI,hI2,_,hR⟩
  have hc2 : 0≤c2 := t4_fixed_upper_constant_nonneg _ _
  have hc3 : 0≤c3 := t4_fixed_upper_constant_nonneg _ _
  have hc4 : 0≤c4 := t4_fixed_upper_constant_nonneg _ _
  have h2 : t4EdgeChooseMean n 2 ≤ (1+c2*t)*μ^2/2 := by simpa [c2,t,μ] using e2
  have h3 : t4EdgeChooseMean n 3 ≤ (1+c3*t)*μ^3/6 := by simpa [c3,t,μ,Nat.factorial] using e3
  have h4 : t4EdgeChooseMean n 4 ≤ (1+c4*t)*μ^4/24 := by simpa [c4,t,μ,Nat.factorial] using e4
  rw [t4_count_mean_pow_div,t4_count_moment_four]
  have hBound : mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ)) +
     14*t4EdgeChooseMean n 2 + 36*t4EdgeChooseMean n 3 + 24*t4EdgeChooseMean n 4 ≤
     M+7*(1+c2*t)*μ^2+6*(1+c3*t)*μ^3+(1+c4*t)*μ^4 := by
    have hM : mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ))≤M := t4_count_mean_upper n
    linarith only [hM,h2,h3,h4]
  refine (div_le_div_of_nonneg_right hBound (pow_nonneg hμ0.le _)).trans ?_
  have hCalc : (M+7*(1+c2*t)*μ^2+6*(1+c3*t)*μ^3+(1+c4*t)*μ^4)/μ^4 =
      M/μ^4+7*(1+c2*t)*(μ⁻¹)^2+6*(1+c3*t)*μ⁻¹+(1+c4*t) := by field_simp [show μ≠0 from hμ0.ne']
  change (M+7*(1+c2*t)*μ^2+6*(1+c3*t)*μ^3+(1+c4*t)*μ^4)/μ^4 ≤ _
  rw [hCalc]
  have hU2 : (1+c2*t)*(μ⁻¹)^2≤(1+c2)*(16*t) :=
    mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left ht1 hc2]) hI2 (sq_nonneg _) (by positivity)
  have hU3 : (1+c3*t)*μ⁻¹≤(1+c3)*(4*t) :=
    mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left ht1 hc3]) hI (by positivity) (by positivity)
  change _ ≤ 1+(256+112*(1+c2)+24*(1+c3)+c4)*t
  change M/μ^4≤256*t at hR
  nlinarith only [hR,hU2,hU3]

def t4SingleRateC : ℝ := Real.sqrt (3*max t4MomentC1 t4MomentC2)
def t4SingleRateExponent : ℝ := t4FixedRateA/8

theorem t4_count_mean_normalized_power :
    ∀ᶠ n : ℕ in atTop,
      |mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ))/t4MeanScale n-1|≤
        t4SingleRateC*(n:ℝ)^(-t4SingleRateExponent) := by
  filter_upwards [t4_moment_lower_rate,t4_moment_upper_rate,eventually_ge_atTop (2:ℕ)] with n h2 h4 hn
  let t := t4FixedRateT n
  let C := max t4MomentC1 t4MomentC2
  let f := fun r => (t4CountEdges n r:ℝ)/t4MeanScale n
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hR := t4_normalization_remainders n hn
  have hμ : 0<t4MeanScale n := hR.1.1
  have ht : 0≤t := hR.1.2.2.1
  have hC : 0≤C := by
    have h0 : 0≤t4MomentC1 := by
      unfold t4MomentC1 t4FixedLowerC t4FixedRateK t4CutErrorConstant
      positivity
    exact h0.trans (le_max_left _ _)
  have hA : 1-C*t≤mean (t4RankN n) (fun r=>(f r)^2) := by
    refine le_trans ?_ h2
    linarith [mul_le_mul_of_nonneg_right (le_max_left t4MomentC1 t4MomentC2) ht]
  have hB : mean (t4RankN n) (fun r=>(f r)^4)≤1+C*t := by
    refine h4.trans ?_
    linarith [mul_le_mul_of_nonneg_right (le_max_right t4MomentC1 t4MomentC2) ht]
  have hSq := t4_first_from_second_fourth (t4RankN n) f (fun _ _=>by dsimp [f]; positivity) (C*t) hA hB
  have hEq : mean (t4RankN n) f = mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ))/t4MeanScale n := by
    simpa only [pow_one] using t4_count_mean_pow_div n 1 (t4MeanScale n)
  rw [←hEq]
  have hh : |mean (t4RankN n) f-1|≤Real.sqrt (3*(C*t)) := by
    rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
    exact hSq
  convert hh using 1
  change Real.sqrt (3*C)*(n:ℝ)^(-t4SingleRateExponent)=Real.sqrt (3*(C*t))
  rw [←mul_assoc,Real.sqrt_mul (show 0≤3*C by positivity)]
  congr 1
  unfold t t4FixedRateT t4SingleRateExponent
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0.le]
  congr 1
  ring
theorem t4_original_single_positive_power :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ,x<n → y<n → x≠y →
      |t4OriginalPositive n {edge x y}/t4Nominal n-1|≤
        t4SingleRateC*(n:ℝ)^(-t4SingleRateExponent) := by
  filter_upwards [t4_count_mean_normalized_power,eventually_ge_atTop (2:ℕ)] with n hn hn2
  intro x y hx hy hxy
  have hR := t4_original_singleton_mean n x y hx hy hxy
  change (n.choose 2:ℝ)*t4OriginalPositive n {edge x y} =
    mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ)) at hR
  have hM : 0<(n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hn2
  rw [←hR,t4MeanScale,mul_div_mul_left _ _ hM.ne'] at hn
  exact hn
end
end JSP960.BookPrivateCavity.SameM
