module

public import TrueFourCycleHigherOffReplicaRawCap
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_higher_off_raw_five_replica_budget (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^4*((15*(sharedUpperRows n:ℝ))^(nativeTerminalDepth n)/
      ((nativeTerminalDepth n).factorial:ℝ))≤(n:ℝ)^(-A) := by
  have hΘ : 0<nativeTerminalTheta := by norm_num [nativeTerminalTheta]
  have h := ((tendsto_rpow_atTop hΘ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop
      (20000*(|A|+4))
  have hNew := eventual_const_rpow_absorption (c:=540)
    (a:=2*sharedCutEta+1/20000) (b:=nativeTerminalTheta)
    (by norm_num [sharedCutEta,nativeTerminalTheta])
  filter_upwards [native_terminal_integer_bounds,h,hNew,eventually_ge_atTop (1:ℕ)] with n hn hL hNewN hN
  obtain ⟨_,hD,hk,_,hRow,_,_,_,_,_⟩ := hn
  have hN' : (1:ℝ)≤n := by exact_mod_cast hN
  have hn0 : (0:ℝ)<n := by linarith
  have hLek : (n:ℝ)^nativeTerminalTheta≤(nativeTerminalDepth n:ℝ) := Nat.le_ceil _
  have hLarge := hL.trans hLek
  have hBall : A+(4:ℝ)≤(1/20000:ℝ)*(nativeTerminalDepth n:ℝ) := by linarith [le_abs_self A]
  have hR : 3*(15*(sharedUpperRows n:ℝ))*(n:ℝ)^(1/20000:ℝ)≤nativeTerminalDepth n := by
    calc
      _ ≤ 540*((n:ℝ)^(2*sharedCutEta)*(n:ℝ)^(1/20000:ℝ)) := by
        have hBound : (sharedUpperRows n:ℝ)≤12*(n:ℝ)^(2*sharedCutEta) := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hBound
          (Real.rpow_nonneg hn0.le (1/20000:ℝ))]
      _ = 540*(n:ℝ)^(2*sharedCutEta+1/20000) := by rw [Real.rpow_add hn0]
      _ ≤ _ := hNewN.trans hLek
  rw [←Real.rpow_natCast (n:ℝ) 4]
  simpa only [Nat.zero_mul,pow_zero,mul_one] using
    (raw_tail_pays_effective_multiplicity (β:=0) (K:=0) hN'
      (show 0≤15*(sharedUpperRows n:ℝ) by positivity) hk hR (by simpa using hBall))

theorem eventually_higher_off_masked_raw_n_pow (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (os : List Offer) (W : ℕ), 0<W → W≤5 →
      os.toFinset.card≤n^3 →
      (∀ e,(incidence os.toFinset e).card≤sharedUpperRows n) →
      ((PriorityClockLaw.clockMeasure JSP960.BookPrivateCavity.clockMeasure)
        {x | ¬higherOffTerminalClockGate (os:=os) (W:=W) (nativeTerminalDepth n) x}).toReal
          ≤ (n:ℝ)^(-A) := by
  filter_upwards [eventually_higher_off_raw_five_replica_budget A, native_terminal_integer_bounds,
    eventually_ge_atTop (5:ℕ)] with n hBudget hI hn
  intro os W hW hW₁ hos hRows
  obtain ⟨_,_,hk,hr,_,_,_,_,_,_⟩ := hI
  refine (higher_off_terminal_clock_gate_failure os W (nativeTerminalDepth n)
    (sharedUpperRows n) hW hk hr hRows).trans ?_
  apply le_trans _ hBudget
  have hW' : (W:ℝ)≤5 := by exact_mod_cast hW₁
  have hn' : (5:ℝ)≤n := by exact_mod_cast hn
  have hos' : (os.toFinset.card:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hos
  have hHead : (os.toFinset.card:ℝ)*W≤(n:ℝ)^4 := by
    calc
      _ ≤ (n:ℝ)^3*n := mul_le_mul hos' (hW'.trans hn') (by positivity) (by positivity)
      _ = _ := by ring
  have hWing : 3*(sharedUpperRows n:ℝ)*W≤15*(sharedUpperRows n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hW' (show 0≤(sharedUpperRows n:ℝ) by positivity)]
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul hHead (pow_le_pow_left₀ (by positivity) hWing _) (by positivity) (by positivity)

#print axioms eventually_higher_off_masked_raw_n_pow
#print axioms eventually_higher_off_raw_five_replica_budget
end
end JSP960.TrueFourCycle
