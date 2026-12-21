module

public import TrueFourCycleNativeTerminalRate
public import TrueFourCycleDepthStrength
public import TerminalDegreeNativeMovingStripeFeasible
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Real JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.OffPathEnvelope
open scoped Topology
noncomputable section

set_option maxHeartbeats 1700000 in
theorem effective_core_halfdepth_native_factorial (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ d : ℕ, nativeTerminalDepth n/2≤d →
      let h := lowerCommonD n
      8*h≤(d:ℝ)+2 ∧
      (2*h)*(2*((4*h)^d/(Nat.factorial (d+1):ℝ)))≤(n:ℝ)^(-A) := by
  have hΘ : 0<nativeTerminalTheta := by norm_num [nativeTerminalTheta]
  have hBig := ((tendsto_rpow_atTop hΘ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).eventually_ge_atTop
    (6+60000*(|A|+2))
  filter_upwards [native_terminal_integer_bounds,hBig,eventually_ge_atTop (16:ℕ)] with n hN hQ hn
  intro d hd h
  let N := (n:ℝ)
  let q := nativeTerminalDepth n
  have hN₁ : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hN₀ : 0<N := zero_lt_one.trans_le hN₁
  obtain ⟨h₁,hMax,_,_,_,_,hRaw,_,_,_⟩ := hN
  have hqLarge : 6+60000*(|A|+2)≤(q:ℝ) := hQ.trans (Nat.le_ceil _)
  have hq6 : 6≤(q:ℝ) := by linarith only [hqLarge,abs_nonneg A]
  have hq3 : (q:ℝ)/3≤(d:ℝ) := by
    have hD : q≤2*d+1 := by
      change q/2≤d at hd
      omega
    have Hd : (q:ℝ)≤2*(d:ℝ)+1 := by exact_mod_cast hD
    linarith only [hq6,Hd]
  have hD₀ : 0<d := by exact_mod_cast (show (0:ℝ)<d by linarith only [hq3,hq6])
  have hh : 0≤h := zero_le_one.trans h₁
  have hRow : 2*h≤(sharedUpperRows n:ℝ) := Nat.le_ceil _
  have hNpow : 1≤N^(1/20000:ℝ) := Real.one_le_rpow hN₁ (by norm_num)
  have hWant : 3*(4*h)*N^(1/20000:ℝ)≤(d:ℝ) := by
    have hJ := mul_le_mul_of_nonneg_right hRow (by positivity : 0≤18*N^(1/20000:ℝ))
    linarith only [hJ,hRaw,hq3,show 3*(6*(sharedUpperRows n:ℝ))*N^(1/20000:ℝ)=
        (sharedUpperRows n:ℝ)*(18*N^(1/20000:ℝ)) by ring,
      show 3*(4*h)*N^(1/20000:ℝ)=12*(h*N^(1/20000:ℝ)) by ring]
  have h8 : 8*h≤(d:ℝ)+2 := by
    have H := mul_le_mul_of_nonneg_left hNpow (show 0≤3*(4*h) by positivity)
    linarith only [H,hWant,hh]
  have hP : 4*h≤N^2 := by
    have hN16 : (16:ℝ)≤N := by dsimp [N]; exact_mod_cast hn
    have hP₀ : N^(2*sharedCutEta)≤N :=
      (Real.rpow_le_rpow_of_exponent_le hN₁ (show 2*sharedCutEta≤1 by norm_num [sharedCutEta]))
        |>.trans_eq (Real.rpow_one _)
    have hF := mul_le_mul_of_nonneg_left hP₀ (show 0≤(16:ℝ) by norm_num)
    have hT := mul_le_mul_of_nonneg_left hMax (show 0≤(4:ℝ) by norm_num)
    nlinarith only [hF,hT,mul_le_mul_of_nonneg_right hN16 hN₀.le]
  have hBal : A+2≤(1/20000:ℝ)*(d:ℝ) := by linarith only [hqLarge,hq3,le_abs_self A]
  have hTail : N^2*((4*h)^d/(Nat.factorial d:ℝ))≤N^(-A) := by
    have H := raw_tail_pays_effective_multiplicity (B:=4*h) (β:=0) (K:=0) (A:=A) (P:=2)
      hN₁ (by positivity) hD₀ hWant (by simpa using hBal)
    rw [←Real.rpow_natCast]
    simpa using H
  refine ⟨h8,?_⟩
  calc
    _ = (4*h)*((4*h)^d/(Nat.factorial (d+1):ℝ)) := by ring
    _ ≤ N^2*((4*h)^d/(Nat.factorial d:ℝ)) := by
      have hFactor : (Nat.factorial d:ℝ)≤(Nat.factorial (d+1):ℝ) := by
        exact_mod_cast Nat.factorial_le (show d≤d+1 by omega)
      exact mul_le_mul hP (div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast Nat.factorial_pos d) hFactor) (by positivity) (by positivity)
    _ ≤ _ := hTail

#print axioms effective_core_halfdepth_native_factorial
end
end JSP960.TrueFourCycle
