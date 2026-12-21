module

public import TrueFourCycleEffectiveRelativeCoreBanGrowth
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology

/-- The analytic short cutoff lies strictly inside the literal native
nonzero depth gate (4L≤q).  No finite canonicity claim is made for the
remainder of the larger native 2q roster. -/
theorem effective_proxy_actual_logsquare_depth {c : ℝ} (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ L : ℕ,(L:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
      4*L≤nativeTerminalDepth n := by
  have hθ : 0<nativeTerminalTheta := by norm_num [nativeTerminalTheta]
  filter_upwards [effective_core_polylog_ban_admitted (v:=nativeTerminalTheta)
    (c:=4*c) hθ (by positivity)] with n hn
  intro L hL
  have h₁ : 4*(L:ℝ)≤(n:ℝ)^nativeTerminalTheta := by
    calc
      _ ≤ 4*(c*(1+Real.log (n:ℝ))^2) := mul_le_mul_of_nonneg_left hL (by norm_num)
      _ = (4*c)*(1+Real.log (n:ℝ))^2 := by ring
      _ ≤ _ := hn
  have hq : (n:ℝ)^nativeTerminalTheta≤(nativeTerminalDepth n:ℝ) := Nat.le_ceil _
  exact_mod_cast h₁.trans hq

#print axioms effective_proxy_actual_logsquare_depth
end JSP960.TrueFourCycle
