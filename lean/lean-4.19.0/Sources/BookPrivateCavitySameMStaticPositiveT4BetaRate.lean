module


public import BookPrivateCavitySameMStaticPositiveT4Asym
public import BookSingleSurvivalPrefixMultiplierRates
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open IntegerCut SpreadFromGuard PrefixMultiplierRates OffPathEnvelope
open Filter Asymptotics
open scoped Topology
noncomputable section

theorem t4_cut_beta_log_pointwise {a : ℝ} (ha : 0<a) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 
      0≤1-t4CutP n ^ t4CutAlpha a k n / t4CutP n ^ k ∧
      1-t4CutP n ^ t4CutAlpha a k n / t4CutP n ^ k ≤
        8*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-a)+9*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-(1/2:ℝ)))) := by
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have hδ := (tendsto_rpow_neg_atTop ha).comp hCast
  have hδ' := hδ.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hLog0 := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hBound : ∀ᶠ n : ℕ in atTop, 0≤δ n ∧ δ n≤1/2 ∧
      0≤t4CutB a k n ∧ t4CutB a k n≤9*(k:ℝ)*(n:ℝ)^(-(1/2:ℝ)) := by
    filter_upwards [hδ',eventually_ge_atTop (12:ℕ)] with n hδn hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hD0 : 0≤δ n := by positivity
    have hD1 : δ n≤1/2 := hδn.le
    have hm := (integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).1
    have hm' : 0<t4CutM n := (Real.rpow_pos_of_pos hn0 ((1:ℝ)/2)).trans_le hm
    have hBeta0 : 0≤t4CutBeta a k n := by
      change 0≤(k:ℝ)*((1+δ n)/(1-δ n))
      exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
    have hBeta3 : t4CutBeta a k n≤3*(k:ℝ) := by
      change (k:ℝ)*((1+δ n)/(1-δ n))≤3*(k:ℝ)
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith : 0<1-δ n)).mpr
        (by linarith)) (by positivity)
    refine ⟨hD0,hD1,div_nonneg (by positivity) hm'.le,?_⟩
    unfold t4CutB
    calc
      _ ≤ (3*(3*(k:ℝ)))/t4CutM n := by gcongr
      _ ≤ _ := by
        rw [Real.rpow_neg hn0.le]
        have hg := div_le_div_of_nonneg_left (by positivity : 0≤3*(3*(k:ℝ)))
          (Real.rpow_pos_of_pos hn0 ((1:ℝ)/2)) hm
        exact hg.trans_eq (by ring)
  have hSmall := ((tendsto_rpow_neg_atTop (show 0<(1/2:ℝ) by norm_num)).comp hCast).const_mul (9*(k:ℝ))
  rw [mul_zero] at hSmall
  have hBtiny : ∀ᶠ n : ℕ in atTop, t4CutB a k n≤1/2 := by
    filter_upwards [hBound,hSmall.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n h h'
    exact h.2.2.2.trans (le_of_lt h')
  have hα : ∀ᶠ n : ℕ in atTop,
      0≤t4CutAlpha a k n-(k:ℝ) ∧ t4CutAlpha a k n-(k:ℝ)≤
         8*(k:ℝ)*(δ n + 9*(k:ℝ)*(n:ℝ)^(-(1/2:ℝ))) := by
    filter_upwards [hBound,hBtiny] with n hn hB1
    have hD1 : 0<1-δ n := by linarith only [hn.2.1]
    have hB : 0<1-t4CutB a k n := by linarith only [hB1]
    let b := t4CutB a k n
    have hB0 : 0≤b := hn.2.2.1
    have hB2 : b≤1/2 := hB1
    have hNum : 0≤2*δ n+b-δ n*b := by
      nlinarith only [hn.1,hB0,mul_nonneg hn.1 (show 0≤1-b by linarith)]
    have hDen : 1/4 ≤ (1-δ n)*(1-b) := by
      have hd : 1/2≤1-δ n := by linarith only [hn.2.1]
      have hb : 1/2≤1-b := by linarith
      have hh := mul_le_mul hd hb (by norm_num : (0:ℝ)≤1/2) hD1.le
      linarith only [hh]
    have he : t4CutAlpha a k n-(k:ℝ)=(k:ℝ)*(2*δ n+b-δ n*b)/((1-δ n)*(1-b)) := by
      change (k:ℝ)*((1+δ n)/(1-δ n))/(1-b)-(k:ℝ)=_
      field_simp [hD1.ne',show 1-b≠0 from hB.ne']
      ring
    rw [he]
    refine ⟨div_nonneg (by positivity) (by positivity),?_⟩
    calc
      _ ≤ (k:ℝ)*(2*δ n+b-δ n*b)/(1/4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hDen
      _ ≤ 8*(k:ℝ)*(δ n+b) := by
        have hh : 2*δ n+b-δ n*b≤2*(δ n+b) := by nlinarith only [hB0,mul_nonneg hn.1 hB0]
        have hh' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) k)
        linarith only [hh']
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hn.2.2.2 _) (by positivity)
  have hSigned : ∀ᶠ n : ℕ in atTop,
      -(8*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-a)+9*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-(1/2:ℝ))))) ≤
      Real.log (t4CutP n)*(t4CutAlpha a k n-(k:ℝ)) ∧
      Real.log (t4CutP n)*(t4CutAlpha a k n-(k:ℝ)) ≤ 0 := by
    filter_upwards [hα,eventually_ge_atTop (12:ℕ),hLog0] with n hn hN hL
    change 1≤Real.log (n:ℝ) at hL
    have hGeom := integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN
    have hPosM : 0<t4CutM n := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _).trans_le hGeom.1
    have hPosM0 : 0<lowerCommonM₀ n := by dsimp [lowerCommonM₀]; exact_mod_cast Nat.choose_pos (show 2≤n by omega)
    have hlogeq : Real.log (t4CutP n)=Real.log (t4CutM n)-Real.log (lowerCommonM₀ n) := by
      change Real.log (t4CutM n/lowerCommonM₀ n)=_
      exact Real.log_div hPosM.ne' hPosM0.ne'
    have hLogNon : Real.log (t4CutP n)≤0 := by
      rw [hlogeq]; exact sub_nonpos.mpr (sub_nonneg.mp hGeom.2.1)
    have hLogLen : -(Real.log (t4CutP n))≤Real.log (n:ℝ) := by
      rw [hlogeq]
      have hh := hGeom.2.2
      change Real.log (lowerCommonM₀ n)-Real.log (t4CutM n)≤(1:ℝ)/2*Real.log (n:ℝ) at hh
      linarith only [hh,hL]
    refine ⟨?_,mul_nonpos_of_nonpos_of_nonneg hLogNon hn.1⟩
    have hh := mul_le_mul hLogLen hn.2 hn.1 (by linarith : 0≤Real.log (n:ℝ))
    have hEq : Real.log (n:ℝ)*(8*(k:ℝ)*(δ n + 9*(k:ℝ)*(n:ℝ)^(-(1/2:ℝ)))) =
        8*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-a)+9*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-(1/2:ℝ)))) := by dsimp [δ]; ring
    rw [hEq,neg_mul] at hh
    linarith only [hh]
  filter_upwards [hSigned,eventually_ge_atTop (12:ℕ)] with n hs hn
  have hGeom := integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
  have hp : 0<t4CutP n := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _).trans_le hGeom.1
  have he : Real.exp (Real.log (t4CutP n)*(t4CutAlpha a k n-(k:ℝ))) =
      t4CutP n ^ t4CutAlpha a k n / t4CutP n ^ k := by
    rw [←Real.rpow_def_of_pos hp,Real.rpow_sub hp,Real.rpow_natCast]
  rw [←he]
  exact ⟨sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hs.2),by linarith [Real.add_one_le_exp (Real.log (t4CutP n)*(t4CutAlpha a k n-(k:ℝ)))]⟩

theorem t4_cut_beta_loss_rate {a b : ℝ} (hb : 0<b) (hba : b<a) (hb2 : b<1/2) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      1-t4CutP n ^ t4CutAlpha a k n/(t4CutP n)^k≤(n:ℝ)^(-b) := by
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogPower {d : ℝ} (hd : 0<d) :
      Tendsto (fun n : ℕ=>Real.log (n:ℝ)*(n:ℝ)^(-d)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero).comp hCast
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    change Real.log (n:ℝ)/(n:ℝ)^d=_
    rw [Real.rpow_neg (by positivity),div_eq_mul_inv]
  have hAr := (hLogPower (d:=a-b) (by linarith)).add
    ((hLogPower (d:=1/2-b) (by linarith)).const_mul (9*(k:ℝ)))
  have hArr := hAr.const_mul (8*(k:ℝ))
  simp only [mul_zero,add_zero] at hArr
  filter_upwards [t4_cut_beta_log_pointwise (show 0<a by linarith) k,
    hArr.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),eventually_ge_atTop (1:ℕ)]
    with n hh hr hn
  change 8*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-(a-b))+9*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-(1/2-b))))<1 at hr
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ht : 0<(n:ℝ)^b := Real.rpow_pos_of_pos hn0 _
  calc
    _ ≤ _ := hh.2
    _ ≤ (n:ℝ)^(-b) := by
      apply (mul_le_mul_iff_left₀ ht).mp
      have e1 : (n:ℝ)^(-a)*(n:ℝ)^b=(n:ℝ)^(-(a-b)) := by rw [←Real.rpow_add hn0]; congr 1; ring
      have e2 : (n:ℝ)^(-(1/2:ℝ))*(n:ℝ)^b=(n:ℝ)^(-(1/2-b)) := by rw [←Real.rpow_add hn0]; congr 1; ring
      have e3 : (n:ℝ)^(-b)*(n:ℝ)^b=1 := by rw [←Real.rpow_add hn0,neg_add_cancel,Real.rpow_zero]
      rw [e3]
      convert hr.le using 1
      calc
        _ = 8*(k:ℝ)*(Real.log (n:ℝ)*((n:ℝ)^(-a)*(n:ℝ)^b)+9*(k:ℝ)*(Real.log (n:ℝ)*((n:ℝ)^(-(1/2:ℝ))*(n:ℝ)^b))) := by ring
        _ = _ := by rw [e1,e2]
end
end JSP960.BookPrivateCavity.SameM
