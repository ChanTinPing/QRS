module


public import BookPrivateCavitySameMStaticPositiveT4Endpoint
public import BookSingleSurvivalPrefixMultiplierRates
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open IntegerCut SpreadFromGuard PrefixMultiplierRates OffPathEnvelope
open Filter Asymptotics
open scoped Topology
noncomputable section

theorem t4_cut_spread_limit {a : ℝ} (ha : 0<a) (q : ℝ) (hq : 0≤q) (k : ℕ) :
    let cap (n : ℕ) := k+6*t4Depth q n+1
    let Y (n : ℕ) := (n:ℝ)^(2*sharedCutEta)
    let δ (n : ℕ) := (n:ℝ)^(-a)
    (∀ᶠ n : ℕ in atTop,spreadLoss (cap n) (Y n) (δ n)≤1) ∧
      Tendsto (fun n=>uniformSpreadMultiplier (cap n) (lowerCommonSteps n) (Y n) (δ n) (lowerCommonM₀ n))
        atTop (𝓝 1) := by
  intro cap Y δ
  let b := min a (2*sharedCutEta)
  have hb : 0<b := lt_min ha (by norm_num [sharedCutEta])
  have hba : b≤a := min_le_left _ _
  have hbη : b≤2*sharedCutEta := min_le_right _ _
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
  have hS := uniform_spread_multiplier_tendsto_one hb cap lowerCommonSteps Y δ lowerCommonM₀ C (1/2) hC hSize
  have hRp := (tendsto_rpow_neg_atTop hb).comp hCast
  have hLp := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) hb).tendsto_div_nhds_zero).comp hCast
  have hL' : Tendsto (fun n : ℕ=>(Real.log (n:ℝ))^2/(n:ℝ)^b) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] using! hLp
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

def t4CutP (n : ℕ) : ℝ := actualFraction sharedCutEta n
def t4CutM (n : ℕ) : ℝ := lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)
def t4CutBeta (a : ℝ) (k n : ℕ) : ℝ :=
  (k:ℝ)*((1+(n:ℝ)^(-a))/(1-(n:ℝ)^(-a)))
def t4CutB (a : ℝ) (k n : ℕ) : ℝ := 3*t4CutBeta a k n/t4CutM n
def t4CutAlpha (a : ℝ) (k n : ℕ) : ℝ := t4CutBeta a k n/(1-t4CutB a k n)

theorem t4_cut_beta_log_limit {a : ℝ} (ha : 0<a) (k : ℕ) :
    (∀ᶠ n : ℕ in atTop, t4CutB a k n≤1/2) ∧
    Tendsto (fun n=>t4CutP n ^ t4CutAlpha a k n / t4CutP n ^ k) atTop (𝓝 1) := by
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have hδ := (tendsto_rpow_neg_atTop ha).comp hCast
  have hδ' := hδ.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hLog0 := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hLogPower {b : ℝ} (hb : 0<b) :
      Tendsto (fun n : ℕ=>Real.log (n:ℝ)*(n:ℝ)^(-b)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero).comp hCast
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
    change Real.log (n:ℝ)/(n:ℝ)^b=_
    rw [Real.rpow_neg (by positivity),div_eq_mul_inv]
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
  have hVal : Tendsto (fun n=>Real.log (t4CutP n)*(t4CutAlpha a k n-(k:ℝ))) atTop (𝓝 0) := by
    have hA := (hLogPower ha).add ((hLogPower (by norm_num : (0:ℝ)<1/2)).const_mul (9*(k:ℝ)))
    have hW := hA.const_mul (8*(k:ℝ))
    simp only [mul_zero,add_zero] at hW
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
    have hN := hW.neg
    rw [neg_zero] at hN
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hN tendsto_const_nhds
      (hSigned.mono (fun _ h=>h.1)) (hSigned.mono (fun _ h=>h.2))
  refine ⟨hBtiny,?_⟩
  have hL := Real.continuous_exp.continuousAt.tendsto.comp hVal
  rw [Real.exp_zero] at hL
  refine hL.congr' ?_
  filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
  have hGeom := integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
  have hp : 0<t4CutP n := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _).trans_le hGeom.1
  change Real.exp (Real.log (t4CutP n)*(t4CutAlpha a k n-(k:ℝ)))=_
  rw [←Real.rpow_def_of_pos hp,Real.rpow_sub hp,Real.rpow_natCast]

end
end JSP960.BookPrivateCavity.SameM

