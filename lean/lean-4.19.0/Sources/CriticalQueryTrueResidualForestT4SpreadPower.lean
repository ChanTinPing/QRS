module

public import BookPrivateCavitySameMStaticPositiveT4Error
public import CriticalQueryTrueResidualForestT4SpreadExponent
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open IntegerCut SpreadFromGuard PrefixMultiplierRates OffPathEnvelope
open Filter Asymptotics
open scoped Topology
noncomputable section

theorem t4_cut_spread_power_upper {a : ℝ} (ha : 0<a) (haEta : a≤2*sharedCutEta)
    (q : ℝ) (hq : 0≤q) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,t4CutS a q k n≤1+2*(n:ℝ)^(-a/2) := by
  let cap (n : ℕ) := k+6*t4Depth q n+1
  let Y (n : ℕ) := (n:ℝ)^(2*sharedCutEta)
  let δ (n : ℕ) := (n:ℝ)^(-a)
  let b := a
  have hb : 0<b := ha
  have hba : b≤a := le_rfl
  have hbη : b≤2*sharedCutEta := haEta
  let V := (q+25)/Real.log 2
  have hV : 0≤V := div_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  let C := (k:ℝ)+6*V+7
  have hC : 0≤C := by unfold C; positivity
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hSize : ∀ᶠ n : ℕ in atTop,
      (cap n:ℝ) ≤ C*(Real.log (n:ℝ))^2 ∧
      (n:ℝ)^b ≤ Y n ∧ (n:ℝ)^b ≤ lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) ∧
      0 ≤ δ n ∧ δ n≤((n:ℝ)^b)⁻¹ ∧
      0≤Real.log (lowerCommonM₀ n)-Real.log (lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)) ∧
      Real.log (lowerCommonM₀ n)-Real.log (lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ))≤
        (1:ℝ)/2*Real.log (n:ℝ) := by
    filter_upwards [hLog,eventually_ge_atTop (12:ℕ)] with n hL hn
    change 1≤Real.log (n:ℝ) at hL
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have he := integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
    have hY : (n:ℝ)^b≤Y n := Real.rpow_le_rpow_of_exponent_le hn1 hbη
    have hbhalf : b≤1/2 := hbη.trans (by norm_num [sharedCutEta])
    have hh := (Real.rpow_le_rpow_of_exponent_le hn1 hbhalf).trans he.1
    have hδ : δ n≤((n:ℝ)^b)⁻¹ := by
      rw [←Real.rpow_neg (by positivity)]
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

  obtain ⟨W,hW,hExp⟩ := uniform_spread_exponent_log_power (b:=b) cap lowerCommonSteps Y δ lowerCommonM₀ C (1/2) hC hSize
  have ha2 : 0<a/2 := by positivity
  have hL0 := ((isLittleO_log_rpow_rpow_atTop (5:ℝ) ha2).tendsto_div_nhds_zero).comp hCast
  have hL' : Tendsto (fun n : ℕ=>(Real.log (n:ℝ))^5/(n:ℝ)^(a/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] using! hL0
  have hW0 := (hL'.const_mul W).eventually (Iio_mem_nhds (show W*0<(1:ℝ) by norm_num))
  have hSmall := ((tendsto_rpow_neg_atTop ha2).comp hCast).eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [hExp,hW0,hSmall,eventually_ge_atTop (1:ℕ)] with n he hl hs hn
  let X := uniformSpreadExponent (cap n) (lowerCommonSteps n) (Y n) (δ n) (lowerCommonM₀ n)
  let t := (n:ℝ)^(-a/2)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ht0 : 0<t := by unfold t; positivity
  have ht1 : t≤1/2 := by
    change (n:ℝ)^(-(a/2))<1/2 at hs
    simpa only [t,neg_div] using hs.le
  have he' : X≤t := by
    refine he.2.trans ?_
    change W*(Real.log (n:ℝ)^5/(n:ℝ)^(a/2))<1 at hl
    have h := mul_le_mul_of_nonneg_right hl.le ht0.le
    rw [one_mul] at h
    convert h using 1
    unfold t b
    rw [show (-a/2:ℝ)= -(a/2) by ring,Real.rpow_neg hn0.le]
    have hInv : ((n:ℝ)^(a/2))⁻¹*((n:ℝ)^(a/2))⁻¹=((n:ℝ)^a)⁻¹ := by
      rw [←mul_inv,←Real.rpow_add hn0,show a/2+a/2=a by ring]
    calc
      _ = W*(Real.log (n:ℝ)^5)*((n:ℝ)^a)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [←hInv,div_eq_mul_inv]; ring
  change Real.exp X≤1+2*t
  have hE := Real.exp_bound_div_one_sub_of_interval he.1 ((he'.trans ht1).trans_lt (by norm_num))
  refine hE.trans ?_
  apply (div_le_iff₀ (by linarith only [he'.trans ht1] : 0<1-X)).mpr
  have hmul := mul_le_mul_of_nonneg_right he' (show 0≤1+2*t by positivity)
  have ht := mul_nonneg ht0.le (show 0≤1-2*t by linarith only [ht1])
  nlinarith only [hmul,ht]

end
end JSP960.BookPrivateCavity.SameM

