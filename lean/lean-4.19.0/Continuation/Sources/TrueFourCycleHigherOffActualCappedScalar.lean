module

public import TrueFourCycleHigherOffNativePaidCell
public import TrueFourCycleHigherOffSeriesNumerics
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology
noncomputable section

def higherOffFixedProfileConstant : ℝ :=
  (3:ℝ)*27^46*19^46*2^51*19^51*((51:ℕ).factorial:ℝ)*3

theorem higher_off_fixed_profile_rate {n d eta p : ℝ} (r J : ℕ)
    (hn : 1≤n) (hd : 0<d) (hp : 0≤p)
    (hr : r≤16) (hJ : J≤8) (he : 0≤eta ∧ eta≤1/100)
    (hRat : n*p^2≤2*d) (hLog : Real.log (1+2*d)≤(3/10000000000:ℝ)*Real.log n)
    (hAbs : higherOffFixedProfileConstant*n^(1+(27/250:ℝ)+1/1000000)≤n^(113/100:ℝ)) :
    let α := (2*46*(J:ℝ))*((1+eta)^2*timeBudget d)
    let β := (1+2*d)^(4*46:ℕ)
    let R : ℝ := (r:ℝ)+2+1
    let N : ℝ := 27^3*n*J
    let A₀ : ℝ := 3*n*27^46*R^46*2^51
    (β*p^(r+2+2)*A₀)*(R^51*((51:ℕ).factorial:ℝ)*Real.exp 1*
      Real.exp (Real.exp 1*(N*p^2*α)))≤n^(113/100:ℝ)*p^(r+4) := by
  intro α β R N A₀
  have hn0 : 0<n := by linarith
  have hl : 0≤Real.log n := Real.log_nonneg hn
  have he3 : Real.exp 1≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hJ' : (J:ℝ)≤8 := by exact_mod_cast hJ
  have hr' : (r:ℝ)≤16 := by exact_mod_cast hr
  have hR : R≤19 := by dsimp [R]; linarith
  have hExp : Real.exp (Real.exp 1*(N*p^2*α))≤n^(27/250:ℝ) := by
    rw [Real.rpow_def_of_pos hn0, mul_comm (Real.log n)]
    apply Real.exp_le_exp.mpr
    exact higher_off_series_exponent_bound hl hd hp hn0.le (by norm_num) ⟨by positivity,hJ'⟩
      he hRat hLog he3
  have hβ : β≤n^(1/1000000:ℝ) := by
    rw [Real.rpow_def_of_pos hn0,mul_comm (Real.log n)]
    exact higher_off_series_beta_bound 46 hl hd (by decide) hLog
  have hA : A₀≤3*n*27^46*19^46*2^51 := by
    dsimp [A₀]
    gcongr
  have hRpow : R^51≤(19:ℝ)^51 := pow_le_pow_left₀ (by dsimp [R]; positivity) hR _
  have hf : A₀*(R^51*((51:ℕ).factorial:ℝ)*Real.exp 1)≤higherOffFixedProfileConstant*n := by
    unfold higherOffFixedProfileConstant
    calc
      _ ≤ (3*n*27^46*19^46*2^51)*
          ((19:ℝ)^51*((51:ℕ).factorial:ℝ)*3) := by
        gcongr
      _ = _ := by ring
  have hConst : 0≤higherOffFixedProfileConstant := by
    unfold higherOffFixedProfileConstant
    positivity
  have hConstN : 0≤higherOffFixedProfileConstant*n := mul_nonneg hConst hn0.le
  have hConstNExp : 0≤higherOffFixedProfileConstant*n*n^(27/250:ℝ) :=
    mul_nonneg hConstN (Real.rpow_nonneg hn0.le _)
  have hp4 : p^(r+2+2)=p^(r+4) := by congr 1
  have regroup (B P A R F E Z : ℝ) :
      (B*P*A)*(R*F*E*Z) = (A*(R*F*E)*Z*B)*P := by ring
  rw [hp4]
  calc
    _ = (A₀*(R^51*((51:ℕ).factorial:ℝ)*Real.exp 1)*
      Real.exp (Real.exp 1*(N*p^2*α))*β)*p^(r+4) := regroup _ _ _ _ _ _ _
    _ ≤ ((higherOffFixedProfileConstant*n)*n^(27/250:ℝ)*n^(1/1000000:ℝ))*p^(r+4) := by
      gcongr
    _ = (higherOffFixedProfileConstant*n^(1+(27/250:ℝ)+1/1000000))*p^(r+4) := by
      rw [Real.rpow_add hn0,Real.rpow_add hn0,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAbs (by positivity)

theorem eventually_higher_off_fixed_profile_constant_absorbs :
    ∀ᶠ n : ℕ in atTop,
      higherOffFixedProfileConstant*(n:ℝ)^(1+(27/250:ℝ)+1/1000000)≤(n:ℝ)^(113/100:ℝ) :=
  eventual_const_rpow_absorption (by norm_num)

theorem eventually_higher_off_scalar_cut_gates :
    ∀ᶠ n : ℕ in atTop,
      let D := lowerCommonD n
      let eta := 3*(n:ℝ)^(-nativeC4CutA/4)
      let p := paddedPrefixDensity (nativeTerminalWidth n) (lowerCommonSteps n)
        n (lowerCommonM₀ n) ((n:ℝ)^(-nativeC4CutA)) (lowerCommonEll n)
      0<D ∧ (0≤p ∧ p≤(n:ℝ)^(-49/100:ℝ)) ∧
      (0≤eta ∧ eta≤1/100) ∧ (n:ℝ)*p^2≤2*D ∧
      Real.log (1+2*D)≤(3/10000000000:ℝ)*Real.log n := by
  have hEta0 : 0<nativeC4CutA := native_c4_cut_a_pos
  have hEta := (((tendsto_rpow_neg_atTop (show 0<nativeC4CutA/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul (3:ℝ))
  rw [mul_zero] at hEta
  have hEta' := hEta.eventually_le_const (show 0<(1/100:ℝ) by norm_num)
  have hNine := eventual_const_rpow_absorption (c:=9) (a:=2*sharedCutEta)
    (b:=3*sharedCutEta) (by norm_num [sharedCutEta])
  have hEight := eventual_const_rpow_absorption (c:=8) (a:=2*sharedCutEta-1)
    (b:=(-98/100:ℝ)) (by norm_num [sharedCutEta])
  have hpadded := eventually_shared_c4_padded_corridor (fun n=>(n:ℝ)^(-nativeC4CutA))
    (show 0<nativeC4CutA/4 by positivity) (canonical_row_delta_eventual hEta0)
  filter_upwards [native_terminal_integer_bounds,hpadded,hEta',hNine,hEight,
    eventually_ge_atTop (12:ℕ)] with n hInt hPad hEtaN hNineN hEightN hn
  intro D eta p
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show (1:ℕ)≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  obtain ⟨hd,hDu,_,_,_,_,_,hWid,_,_⟩ := hInt
  obtain ⟨_,_,hRat⟩ := hPad (nativeTerminalWidth n) hWid
  have hd' : 0<D := by dsimp [D]; linarith
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm' : 0<lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hm
  have hm₀ : 0<lowerCommonM₀ n := by
    linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)]
  have hp0 : 0≤p := by unfold p paddedPrefixDensity; positivity
  have hRat' : (n:ℝ)*p^2≤2*D := by nlinarith only [hRat,hd]
  have hP : p≤(n:ℝ)^(-49/100:ℝ) := by
    apply (sq_le_sq₀ hp0 (by positivity)).mp
    have hSq : (((n:ℝ)^(-49/100:ℝ))^(2:ℕ))=(n:ℝ)^(-98/100:ℝ) := by
      calc
        _ = ((n:ℝ)^(-49/100:ℝ))^(2:ℝ) := by
          exact (Real.rpow_natCast ((n:ℝ)^(-49/100:ℝ)) 2).symm
        _ = _ := by rw [←Real.rpow_mul hn0.le]; norm_num
    rw [hSq]
    calc
      _ ≤ 2*D/(n:ℝ) := (le_div_iff₀ hn0).mpr (by simpa [mul_comm] using hRat')
      _ ≤ 8*(n:ℝ)^(2*sharedCutEta)/(n:ℝ) := by
        apply div_le_div_of_nonneg_right _ hn0.le
        nlinarith only [hDu]
      _ = 8*(n:ℝ)^(2*sharedCutEta-1) := by rw [Real.rpow_sub hn0,Real.rpow_one,mul_div_assoc]
      _ ≤ _ := hEightN
  have hLog : Real.log (1+2*D)≤(3/10000000000:ℝ)*Real.log n := by
    have hNpow : (1:ℝ)≤(n:ℝ)^(2*sharedCutEta) := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [sharedCutEta])
    have hBig : 1+2*D≤(n:ℝ)^(3*sharedCutEta) :=
      (show 1+2*D≤9*(n:ℝ)^(2*sharedCutEta) by nlinarith only [hNpow,hDu]).trans hNineN
    have hh := Real.log_le_log (by positivity : 0<1+2*D) hBig
    rw [Real.log_rpow hn0] at hh
    simpa [sharedCutEta,div_eq_mul_inv] using hh
  refine ⟨hd',⟨hp0,hP⟩,⟨by unfold eta; positivity,?_⟩,hRat',hLog⟩
  simpa only [eta,show -(nativeC4CutA/4)=-nativeC4CutA/4 by ring] using! hEtaN

#print axioms eventually_higher_off_scalar_cut_gates
#print axioms higher_off_fixed_profile_rate
end
end JSP960.TrueFourCycle
