module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeLongRosterMask
public import TrueFourCycleEffectiveSignedResourceProxyPathActualShortRebase
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

def effectiveProxyNativeShortCoefficient : ℝ :=
  2*((2*(300:ℝ)^2+1)/Real.log 2+1)

theorem effective_proxy_native_short_coefficient_nonneg :
    0≤effectiveProxyNativeShortCoefficient := by
  unfold effectiveProxyNativeShortCoefficient
  have h : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  positivity

/-- Precisely the complementary cone mask selected by the positive
long discard satisfies the retained uniform relative-law input.
Invalid cells and beyond-depth cells need neither comparison. -/
theorem effective_proxy_native_kept_cell_length
    {n L v : ℕ} {xs : Fin (L+1)↪ℕ}
    (hN : 1≤n) (hL : 3≤L) (hDepth : 4*L≤nativeTerminalDepth n)
    (hKeep : ¬effectiveProxyLongEffectiveMask n (.cone v L xs)) :
    (L:ℝ)+1≤effectiveProxyNativeShortCoefficient*(1+Real.log (n:ℝ))^2 := by
  let A := (2*(300:ℝ)^2+1)/Real.log 2
  let x := Real.log (n:ℝ)
  let d := effectiveProxyNativeLongRosterStart n
  have hd : L/2<d := by
    by_contra! hh
    exact hKeep ⟨hL,hDepth,hh⟩
  have hLd : L+1≤2*d := by omega
  have hLd' : (L:ℝ)+1≤2*(d:ℝ) := by exact_mod_cast hLd
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have ha : 0≤A := by unfold A;positivity
  have hx : 0≤x := Real.log_nonneg (by exact_mod_cast hN)
  have hC := (Nat.ceil_lt_add_one (mul_nonneg ha (sq_nonneg x))).le
  have hC' : (d:ℝ)≤A*x^2+1 := hC
  have H := mul_le_mul_of_nonneg_left hC' (by norm_num : (0:ℝ)≤2)
  refine hLd'.trans (H.trans ?_)
  change 2*(A*x^2+1)≤2*(A+1)*(1+x)^2
  have H₁ := mul_le_mul_of_nonneg_left (show x^2≤(1+x)^2 by nlinarith) ha
  have H₂ : 1≤(1+x)^2 := by nlinarith
  nlinarith only [H₁,H₂]

#print axioms effective_proxy_native_kept_cell_length
end
end JSP960.TrueFourCycle
