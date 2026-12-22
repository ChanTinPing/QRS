module

public import TrueFourCycleNativeTerminalHighTransport
public import TrueFourCycleNativeTerminalBanned
public import TrueFourCycleNativeTerminalPairIntegral
public import TrueFourCycleNativeTerminalRawFailure
public import TrueFourCycleSharedPaddedCorridor
public import TrueFourCycleSharpPaddedRate
public import TrueFourCycleDepthStrength
public import BookJointSurvivalIntegerWidth
@[expose] public section

/-! Numerical choices for the same accepted integer cut. The terminal
two-branch word uses a smaller polynomial depth than the many-root
book proof so that its finite omission entropy fits the second moment. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def nativeTerminalTheta : ℝ := 1/10000
def nativeTerminalDepth (n : ℕ) : ℕ := ⌈(n:ℝ)^nativeTerminalTheta⌉₊
def nativeTerminalWidth (n : ℕ) : ℕ := 44+12160*nativeTerminalDepth n

theorem native_terminal_width_cover (n : ℕ) (e f : Edge) :
    ({e,f}:Finset Edge).card+40+2*(2*(19*40)*(4*nativeTerminalDepth n)+1)≤nativeTerminalWidth n := by
  have h := Finset.card_insert_le e ({f}:Finset Edge)
  rw [Finset.card_singleton] at h
  unfold nativeTerminalWidth
  omega

theorem native_terminal_integer_bounds :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let D := lowerCommonD n
      let k := nativeTerminalDepth n
      let row := sharedUpperRows n
      1≤D ∧ D≤4*N^(2*sharedCutEta) ∧
      0<k ∧ 0<row ∧ (row:ℝ)≤3*D ∧
      8*Real.exp 1*D≤k ∧ 3*(6*(row:ℝ))*N^(1/20000:ℝ)≤k ∧
      (nativeTerminalWidth n:ℝ)≤N^(1/500:ℝ) ∧
      (2*k+1:ℝ)≤N^(1/8000:ℝ) ∧ 1+2*D≤N^(1/8000:ℝ) := by
  have hLen := eventual_const_rpow_absorption (c:=216)
    (a:=2*sharedCutEta+1/20000) (b:=nativeTerminalTheta)
    (by norm_num [sharedCutEta,nativeTerminalTheta])
  have hCost := eventual_const_rpow_absorption (c:=24364) (a:=nativeTerminalTheta)
    (b:=(1/500:ℝ)) (by norm_num [nativeTerminalTheta])
  have hDepth := eventual_const_rpow_absorption (c:=5) (a:=nativeTerminalTheta)
    (b:=(1/8000:ℝ)) (by norm_num [nativeTerminalTheta])
  have hD := eventual_const_rpow_absorption (c:=9) (a:=2*sharedCutEta)
    (b:=(1/8000:ℝ)) (by norm_num [sharedCutEta])
  filter_upwards [hLen,hCost,hDepth,hD,eventually_ge_atTop (12:ℕ)] with n hL hC hK hQ hn
  intro N D k row
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := by linarith
  have hB : 0≤sharedCutEta := sharedCutEta_lower_admissible.1.le
  have hB' : sharedCutEta≤(1:ℝ)/2 := by norm_num [sharedCutEta]
  obtain ⟨_,_,hDb,hDu⟩ := integer_cut_polynomial_corridor hB hB' hn
  change N^(2*sharedCutEta)≤D at hDb
  change D≤4*(N^sharedCutEta)^2 at hDu
  have hDu' : D≤4*N^(2*sharedCutEta) := by
    rwa [←Real.rpow_mul_natCast hN0.le,show sharedCutEta*(2:ℕ)=2*sharedCutEta by push_cast; ring] at hDu
  have hNpow : 1≤N^nativeTerminalTheta := Real.one_le_rpow hN (by norm_num [nativeTerminalTheta])
  have hD1 : 1≤D := (Real.one_le_rpow hN (by positivity)).trans hDb
  have hKr : N^nativeTerminalTheta≤(k:ℝ) := Nat.le_ceil _
  have hKmax : (k:ℝ)≤N^nativeTerminalTheta+1 := (Nat.ceil_lt_add_one (by positivity : 0≤N^nativeTerminalTheta)).le
  have hK0 : 0<k := by exact_mod_cast (show 0<(k:ℝ) by linarith)
  have hRow : (2*D)≤(row:ℝ) := Nat.le_ceil _
  have hRmax : (row:ℝ)≤3*D := by
    have h := Nat.ceil_lt_add_one (show 0≤2*D by linarith)
    change (row:ℝ)<2*D+1 at h
    linarith
  have hR0 : 0<row := by exact_mod_cast (show 0<(row:ℝ) by linarith)
  have hRpow : 3*(6*(row:ℝ))*N^(1/20000:ℝ)≤(k:ℝ) := by
    apply le_trans _ (hL.trans hKr)
    change 3*(6*(row:ℝ))*N^(1/20000:ℝ)≤216*N^(2*sharedCutEta+1/20000)
    rw [Real.rpow_add hN0]
    have hh := mul_le_mul_of_nonneg_right hDu' (by positivity : 0≤N^(1/20000:ℝ))
    have hR := mul_le_mul_of_nonneg_right hRmax (by positivity : 0≤N^(1/20000:ℝ))
    nlinarith only [hh,hR]
  have hExp : Real.exp 1≤3 := by
    have h := Real.exp_bound' (x:=(1:ℝ)) (n:=3) (by norm_num) le_rfl (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
    linarith
  have h8 : 8*Real.exp 1*D≤(k:ℝ) := by
    have hN' : 1≤N^(1/20000:ℝ) := Real.one_le_rpow hN (by norm_num)
    have h1 : 18*(row:ℝ)≤3*(6*(row:ℝ))*N^(1/20000:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hN' (show 0≤(row:ℝ) by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hExp (show 0≤D by linarith)
    linarith
  have hWidth : (nativeTerminalWidth n:ℝ)≤N^(1/500:ℝ) := by
    apply le_trans _ hC
    unfold nativeTerminalWidth
    push_cast
    change 44+12160*(k:ℝ)≤24364*N^nativeTerminalTheta
    linarith
  refine ⟨hD1,hDu',hK0,hR0,hRmax,h8,hRpow,hWidth,?_,?_⟩
  · exact (show 2*(k:ℝ)+1≤5*N^nativeTerminalTheta by linarith).trans hK
  · have hPow : 1≤N^(2*sharedCutEta) := Real.one_le_rpow hN (by positivity)
    exact (show 1+2*D≤9*N^(2*sharedCutEta) by linarith).trans hQ

def nativeTerminalLowBudget (n : ℕ) (a : ℝ) : ℝ :=
  let D := lowerCommonD n
  let k := nativeTerminalDepth n
  let r := sharedUpperRows n
  let β := (1+3*(n:ℝ)^(-a/4))^2
  9*(((38*38+1:ℕ):ℝ)*(2*(k:ℝ)+1)^(38*38)*(1+2*D)^(38*38)*
    Real.exp (9*(r:ℝ)*(β*timeBudget D)))

set_option maxHeartbeats 1200000 in
theorem eventually_native_terminal_low_budget {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, nativeTerminalLowBudget n a≤(n:ℝ)^(2/5:ℝ) := by
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hδ := (((tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp hCast).const_mul (3:ℝ))
  rw [mul_zero] at hδ
  have hEta := hδ.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hAbs := eventual_const_rpow_absorption (c:=13005) (a:= (2942:ℝ)/8000) (b:= (2/5:ℝ))
    (by norm_num)
  filter_upwards [native_terminal_integer_bounds,hEta,hAbs,eventually_ge_atTop (1:ℕ)] with n hX hE hA hn
  let N := (n:ℝ)
  let D := lowerCommonD n
  let k := nativeTerminalDepth n
  let r := sharedUpperRows n
  let β := (1+3*N^(-a/4))^2
  obtain ⟨hD,_,_,_,hR,_,_,_,hK,hQ⟩ := hX
  have hN0 : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  have hD0 : 0<D := by linarith
  have hβ : β≤4 := by
    have hE' : 3*N^(-a/4)≤1 := by simpa only [Function.comp_def, show -(a/4)=-a/4 by ring] using! hE
    exact (pow_le_pow_left₀ (by dsimp [N]; positivity : (0:ℝ)≤1+3*N^(-a/4))
      (by linarith : (1+3*N^(-a/4))≤2) 2).trans_eq (by norm_num)
  have hLn : 0≤Real.log (1+2*D) := Real.log_nonneg (by linarith)
  have hE0 : 0≤β := sq_nonneg _
  have hCalc : 9*(r:ℝ)*(β*timeBudget D)≤54*Real.log (1+2*D) := by
    have hRB : (r:ℝ)*β≤12*D := by
      have hMul := mul_le_mul hR hβ hE0 (show 0≤3*D by positivity)
      linarith only [hMul]
    unfold timeBudget
    calc
      _ = (9*((r:ℝ)*β))*Real.log (1+2*D)/(2*D) := by ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0<2*D)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hRB hLn]
  have hExp : Real.exp (9*(r:ℝ)*(β*timeBudget D))≤(1+2*D)^54 := by
    rw [←Real.rpow_natCast (1+2*D) 54,Real.rpow_def_of_pos (by linarith : 0<1+2*D)]
    exact Real.exp_le_exp.mpr (hCalc.trans_eq (by push_cast; ring))
  have hExpN : Real.exp (9*(r:ℝ)*(β*timeBudget D))≤(N^(1/8000:ℝ))^54 :=
    hExp.trans (pow_le_pow_left₀ (by positivity) hQ _)
  change 9*((1445:ℝ)*(2*(k:ℝ)+1)^1444*(1+2*D)^1444*
    Real.exp (9*(r:ℝ)*(β*timeBudget D)))≤N^(2/5:ℝ)
  calc
    _ ≤ 13005*((N^(1/8000:ℝ))^1444*(N^(1/8000:ℝ))^1444*(N^(1/8000:ℝ))^54) := by
      have h1 := pow_le_pow_left₀ (by positivity : 0≤2*(k:ℝ)+1) hK 1444
      have h2 := pow_le_pow_left₀ (by positivity : 0≤1+2*D) hQ 1444
      have hM := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hExpN
        (Real.exp_nonneg _) (by positivity)
      have hConst : (9:ℝ)*1445=13005 := by norm_num
      rw [←mul_assoc,←mul_assoc,←mul_assoc,hConst]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hM (show (0:ℝ)≤13005 by norm_num)
    _ = 13005*N^((2942:ℝ)/8000) := by
      rw [←pow_add,←pow_add,←Real.rpow_mul_natCast hN0.le]
      congr 2
      norm_num
    _ ≤ _ := hA

theorem eventually_native_terminal_raw_after_candidates (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^3*((6*(sharedUpperRows n:ℝ))^(nativeTerminalDepth n)/
      ((nativeTerminalDepth n).factorial:ℝ))≤(n:ℝ)^(-A) := by
  have hΘ : 0<nativeTerminalTheta := by norm_num [nativeTerminalTheta]
  have h := ((tendsto_rpow_atTop hΘ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop
      (20000*(|A|+3))
  filter_upwards [native_terminal_integer_bounds,h,eventually_ge_atTop (1:ℕ)] with n hn hL hN
  obtain ⟨_,_,hk,_,_,_,hR,_,_,_⟩ := hn
  have hN' : (1:ℝ)≤n := by exact_mod_cast hN
  have hLek : (n:ℝ)^nativeTerminalTheta≤(nativeTerminalDepth n:ℝ) := Nat.le_ceil _
  have hLarge := hL.trans hLek
  have hBall : A+(3:ℝ)≤(1/20000:ℝ)*(nativeTerminalDepth n:ℝ) := by linarith [le_abs_self A]
  rw [←Real.rpow_natCast (n:ℝ) 3]
  simpa only [Nat.zero_mul,pow_zero,mul_one] using
    (raw_tail_pays_effective_multiplicity (β:=0) (K:=0) hN'
      (show 0≤6*(sharedUpperRows n:ℝ) by positivity) hk hR (by simpa using hBall))

end
end JSP960.TrueFourCycle

