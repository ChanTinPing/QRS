module

public import BookPrivateCavitySameMStaticPositiveT4EdgeScale
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped Topology
noncomputable section

theorem t4_choose_scaled_upper (k : ℕ) (hk : 2≤k)
    (hR : ((k:ℝ)+55)*sharedCutEta<1/2) (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop,
      t4EdgeChooseMean n k≤(1+τ)*(t4MeanScale n)^k/(k.factorial:ℝ) := by
  filter_upwards [t4_choose_probability_upper k hk hR τ hτ] with n hn
  refine hn.trans ?_
  have hM : ((n.choose 2).choose k:ℝ) ≤ (n.choose 2:ℝ)^k/(k.factorial:ℝ) := by
    exact Nat.choose_le_pow_div k (n.choose 2)
  have hmul := mul_le_mul_of_nonneg_right hM (show 0≤(1+τ)*(t4Nominal n)^k by unfold t4Nominal; positivity)
  convert hmul using 1
  unfold t4MeanScale
  rw [mul_pow]
  ring

theorem t4_second_normalized_lower (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop,
      1-δ ≤ mean (t4RankN n) (fun r=>((t4CountEdges n r:ℝ)/t4MeanScale n)^2) := by
  have hh := t4_choose_two_probability_lower (δ/2) (by positivity)
  have hMlower : ∀ᶠ n : ℕ in atTop, 2/δ ≤ (n.choose 2:ℝ) := by
    have hμ := Filter.tendsto_atTop.mp t4MeanScale_tendsto (2/δ)
    filter_upwards [hμ,eventually_ge_atTop (2:ℕ)] with n h hn
    refine h.trans ?_
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    have hp : 1≤Real.sqrt (2*(n:ℝ)) := by
      have hS := Real.sq_sqrt (show 0≤2*(n:ℝ) by positivity)
      nlinarith [Real.sqrt_nonneg (2*(n:ℝ))]
    unfold t4MeanScale t4Nominal
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp)
  filter_upwards [hh,hMlower,eventually_ge_atTop (2:ℕ)] with n hh hM hn
  rw [t4_count_mean_pow_div]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hμ : 0<t4MeanScale n :=
    lt_of_lt_of_le (by positivity) (t4MeanScale_lower n hn)
  have hp : 0<(t4Nominal n) := by
    have : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    unfold t4Nominal
    positivity
  let M : ℝ := (n.choose 2:ℝ)
  have hMD : 2≤M*δ := (div_le_iff₀ hδ).mp hM
  have hM0 : 0<M := lt_of_lt_of_le (by positivity : 0<(2:ℝ)/δ) hM
  have hSlope : (1-δ)*M^2 ≤ M*(M-1)*(1-δ/2) := by
    have hIn : (1-δ)*M≤(M-1)*(1-δ/2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hIn hM0.le]
  rw [Nat.cast_choose_two] at hh
  apply (le_div_iff₀ (pow_pos hμ _)).mpr
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by norm_num : 0≤(2:ℝ))).trans
    (t4_count_moment_two_lower n))
  change (1-δ)*(M*t4Nominal n)^2≤2*(M*(M-1)/2*((1-δ/2)*(t4Nominal n)^2))
  calc
    _ = ((1-δ)*M^2)*(t4Nominal n)^2 := by ring
    _ ≤ (M*(M-1)*(1-δ/2))*(t4Nominal n)^2 := mul_le_mul_of_nonneg_right hSlope (sq_nonneg _)
    _ = _ := by ring

theorem t4_fourth_normalized_upper (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop,
       mean (t4RankN n) (fun r=>((t4CountEdges n r:ℝ)/t4MeanScale n)^4) ≤ 1+δ := by
  let τ := δ/2
  have hτ : 0<τ := by positivity
  have h2 := t4_choose_scaled_upper 2 (by decide) (by norm_num [sharedCutEta]) τ hτ
  have h3 := t4_choose_scaled_upper 3 (by decide) (by norm_num [sharedCutEta]) τ hτ
  have h4 := t4_choose_scaled_upper 4 (by decide) (by norm_num [sharedCutEta]) τ hτ
  have hInv : Tendsto (fun n : ℕ=>(t4MeanScale n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp t4MeanScale_tendsto
  have hRem : Tendsto (fun n : ℕ=>
      (n.choose 2:ℝ)/(t4MeanScale n)^4
      + 7*(1+τ)*((t4MeanScale n)⁻¹)^2 + 6*(1+τ)*(t4MeanScale n)⁻¹) atTop (𝓝 0) := by
    simpa using
      ((t4_edgeMoment_small_first.add ((hInv.pow 2).const_mul (7*(1+τ)))).add
        (hInv.const_mul (6*(1+τ))))
  filter_upwards [h2,h3,h4,hRem.eventually (gt_mem_nhds hτ),eventually_ge_atTop (2:ℕ)]
    with n h2 h3 h4 hRem hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hμ : 0<t4MeanScale n :=
    lt_of_lt_of_le (by positivity) (t4MeanScale_lower n hn)
  rw [t4_count_mean_pow_div,t4_count_moment_four]
  have hBound : mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ)) +
     14*t4EdgeChooseMean n 2 + 36*t4EdgeChooseMean n 3 + 24*t4EdgeChooseMean n 4 ≤
     (n.choose 2:ℝ) + 7*(1+τ)*(t4MeanScale n)^2 +
       6*(1+τ)*(t4MeanScale n)^3 + (1+τ)*(t4MeanScale n)^4 := by
    norm_num at h2 h3 h4
    linarith [t4_count_mean_upper n]
  refine (div_le_div_of_nonneg_right hBound (by positivity)).trans ?_
  have hCalc : ((n.choose 2:ℝ) + 7*(1+τ)*(t4MeanScale n)^2 +
       6*(1+τ)*(t4MeanScale n)^3 + (1+τ)*(t4MeanScale n)^4)/(t4MeanScale n)^4 =
      ((n.choose 2:ℝ)/(t4MeanScale n)^4+7*(1+τ)*((t4MeanScale n)⁻¹)^2+
      6*(1+τ)*(t4MeanScale n)⁻¹)+(1+τ) := by field_simp; ring
  rw [hCalc]
  change _ < τ at hRem
  dsimp [τ] at hRem ⊢
  linarith
theorem t4_count_mean_normalized_near (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop,
      |mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ))/t4MeanScale n-1|<τ := by
  let δ := min 1 (τ^2/6)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδτ : δ≤τ^2/6 := min_le_right _ _
  filter_upwards [t4_second_normalized_lower δ hδ,t4_fourth_normalized_upper δ hδ,
    eventually_ge_atTop (2:ℕ)] with n h2 h4 hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hμ : 0<t4MeanScale n := lt_of_lt_of_le (by positivity) (t4MeanScale_lower n hn)
  let f := fun r => (t4CountEdges n r:ℝ)/t4MeanScale n
  have hSq := t4_first_from_second_fourth (t4RankN n) f (fun _ _=>by dsimp [f]; positivity) δ h2 h4
  have hEq : mean (t4RankN n) f = mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ))/t4MeanScale n := by
    simpa only [pow_one] using t4_count_mean_pow_div n 1 (t4MeanScale n)
  rw [hEq] at hSq
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg τ]

theorem t4_original_single_positive (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ,x<n → y<n → x≠y →
      |t4OriginalPositive n {edge x y}/t4Nominal n-1|<τ := by
  filter_upwards [t4_count_mean_normalized_near τ hτ,eventually_ge_atTop (2:ℕ)] with n hn hn2
  intro x y hx hy hxy
  have hh0 := t4_original_singleton_mean n x y hx hy hxy
  change (n.choose 2:ℝ)*t4OriginalPositive n {edge x y} =
    mean (t4RankN n) (fun r=>(t4CountEdges n r:ℝ)) at hh0
  have hM : 0<(n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hn2
  rw [←hh0,t4MeanScale,mul_div_mul_left _ _ hM.ne'] at hn
  exact hn
end
end JSP960.BookPrivateCavity.SameM
