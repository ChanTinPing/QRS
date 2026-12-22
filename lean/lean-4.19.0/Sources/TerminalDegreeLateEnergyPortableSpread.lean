module

public import BookPrivateCavitySameMStaticPositiveT4Asym
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open IntegerCut SpreadFromGuard PrefixMultiplierRates OffPathEnvelope
open Filter Asymptotics
open scoped Topology
noncomputable section

theorem t4_arbitrary_cut_spread_limit {a η : ℝ} (ha : 0<a) (hη : 0<η) (hη1 : η≤1/2) (q : ℝ) (hq : 0≤q) (k : ℕ) :
    let cap (n : ℕ) := k+6*t4Depth q n+1
    let Y (n : ℕ) := (n:ℝ)^(2*η)
    let δ (n : ℕ) := (n:ℝ)^(-a)
    (∀ᶠ n : ℕ in atTop,spreadLoss (cap n) (Y n) (δ n)≤1) ∧
      Tendsto (fun n=>uniformSpreadMultiplier (cap n) (actualCut η n) (Y n) (δ n) (lowerCommonM₀ n))
        atTop (𝓝 1) := by
  intro cap Y δ
  let b := min a (min (2*η) (1/2))
  have hb : 0<b := lt_min ha (lt_min (by positivity) (by norm_num))
  have hba : b≤a := min_le_left _ _
  have hbη : b≤2*η := (min_le_right _ _).trans (min_le_left _ _)
  let V := (q+25)/Real.log 2
  have hV : 0≤V := div_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  let C := (k:ℝ)+6*V+7
  have hC : 0≤C := by unfold C; positivity
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hSize : ∀ᶠ n : ℕ in atTop,
      (cap n:ℝ) ≤ C*(Real.log (n:ℝ))^2 ∧
      (n:ℝ)^b ≤ Y n ∧ (n:ℝ)^b ≤ lowerCommonM₀ n-3*(actualCut η n:ℝ) ∧
      0 ≤ δ n ∧ δ n≤((n:ℝ)^b)⁻¹ ∧
      0≤Real.log (lowerCommonM₀ n)-Real.log (lowerCommonM₀ n-3*(actualCut η n:ℝ)) ∧
      Real.log (lowerCommonM₀ n)-Real.log (lowerCommonM₀ n-3*(actualCut η n:ℝ))≤
        (1:ℝ)/2*Real.log (n:ℝ) := by
    filter_upwards [hLog,eventually_ge_atTop (12:ℕ)] with n hL hn
    change 1≤Real.log (n:ℝ) at hL
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have he := integer_cut_log_and_edges hη.le hη1 hn
    have hY : (n:ℝ)^b≤Y n := Real.rpow_le_rpow_of_exponent_le hn1 hbη
    have hbhalf : b≤1/2 := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (Real.rpow_le_rpow_of_exponent_le hn1 hbhalf).trans he.1
    have hδ : δ n≤((n:ℝ)^b)⁻¹ := by
      rw [←Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hd : (t4Depth q n:ℝ) ≤ V*Real.log (n:ℝ)+1 := by
      apply (Nat.ceil_lt_add_one ?_).le.trans_eq
      · dsimp [V]
        ring
      · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.log_nonneg (by norm_num))
    refine ⟨?_,hY,hh,by positivity,hδ,he.2.1,he.2.2⟩
    have hLs : Real.log (n:ℝ)≤(Real.log (n:ℝ))^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0≤Real.log (n:ℝ) by linarith)]
    have hLs' : 1≤(Real.log (n:ℝ))^2 := by linarith
    dsimp [cap]
    push_cast
    calc
      _ ≤ (k:ℝ)+6*(V*Real.log (n:ℝ)+1)+1 := by linarith
      _ ≤ _ := by
        dsimp [C]
        nlinarith only [mul_le_mul_of_nonneg_left hLs hV,hLs',
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr hLs')]
  have hS := uniform_spread_multiplier_tendsto_one hb cap (actualCut η) Y δ lowerCommonM₀ C (1/2) hC hSize
  have hRp := (tendsto_rpow_neg_atTop hb).comp hCast
  have hLp := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) hb).tendsto_div_nhds_zero).comp hCast
  have hL' : Tendsto (fun n : ℕ=>(Real.log (n:ℝ))^2/(n:ℝ)^b) atTop (𝓝 0) := by
    simpa only [Function.comp_def, show (2:ℝ)=((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] using hLp
  have hW := hRp.const_mul (2:ℝ) |>.add (hL'.const_mul (C/2))
  simp only [mul_zero,add_zero] at hW
  refine ⟨?_,hS⟩
  filter_upwards [hSize,hW.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_ge_atTop (12:ℕ)] with n hs hw hn
  change 2*(n:ℝ)^(-b)+(C/2)*((Real.log (n:ℝ))^2/(n:ℝ)^b)<1 at hw
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hBn : 0<(n:ℝ)^b := Real.rpow_pos_of_pos hn0 _
  have hY0 := hBn.trans_le hs.2.1
  have hCap : (cap n:ℝ)/(2*Y n) ≤ (C/2)*((Real.log (n:ℝ))^2/(n:ℝ)^b) := by
    calc
      _ ≤ (C*(Real.log (n:ℝ))^2)/(2*Y n) := div_le_div_of_nonneg_right hs.1 (by positivity)
      _ ≤ (C*(Real.log (n:ℝ))^2)/(2*(n:ℝ)^b) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact hs.2.1)
      _ = _ := by ring
  have hδ := hs.2.2.2.2.1
  rw [←Real.rpow_neg hn0.le] at hδ
  unfold spreadLoss
  linarith only [hCap,hδ,hw]

#print axioms t4_arbitrary_cut_spread_limit
end
end JSP960.BookPrivateCavity.SameM
