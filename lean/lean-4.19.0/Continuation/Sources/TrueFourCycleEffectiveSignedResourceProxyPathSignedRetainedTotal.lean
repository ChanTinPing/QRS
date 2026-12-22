module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedSize
public import TrueFourCycleEffectiveSignedResourceProxyPathActualShortDepth
public import TrueFourCycleEffectiveSignedResourceProxyPathTotalCutRectHead
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxySignedTotalCut (n : ℕ) : ℕ := 2*effectiveProxyNativeLongRosterStart n-1

/-- The native q/4 restriction is redundant on the retained log²
window for all large n. This exact interval is needed to match the
signed triangular two-arm truncation, not merely to bound its size. -/
theorem effective_proxy_signed_retained_total :
    ∀ᶠ n : ℕ in atTop,
      effectiveProxyMixedRetainedLengths n=Icc 3 (effectiveProxySignedTotalCut n) := by
  let A := (2*(300:ℝ)^2+1)/Real.log 2
  have hA : 0≤A := by
    have := Real.log_pos (show (1:ℝ)<2 by norm_num)
    unfold A
    positivity
  filter_upwards [effective_proxy_actual_logsquare_depth
    effective_proxy_native_short_coefficient_nonneg,eventually_ge_atTop (1:ℕ)] with n hDepth hn
  let d := effectiveProxyNativeLongRosterStart n
  let x := Real.log (n:ℝ)
  have hx : 0≤x := Real.log_nonneg (by exact_mod_cast hn)
  have hd : (d:ℝ)≤A*x^2+1 := (Nat.ceil_lt_add_one (mul_nonneg hA (sq_nonneg x))).le
  have hp : 2*(d:ℝ)≤effectiveProxyNativeShortCoefficient*(1+x)^2 := by
    change _≤2*(A+1)*(1+x)^2
    have H₁ := mul_le_mul_of_nonneg_left (show x^2≤(1+x)^2 by nlinarith) hA
    have H₂ : 1≤(1+x)^2 := by nlinarith
    nlinarith only [hd,H₁,H₂]
  ext L
  simp only [effectiveProxyMixedRetainedLengths,mem_filter,mem_range,mem_Icc,effectiveProxySignedTotalCut]
  change (L<2*nativeTerminalDepth n+1 ∧ 3≤L ∧
    4*L≤nativeTerminalDepth n ∧ L/2<d)↔3≤L ∧ L≤2*d-1
  constructor
  · rintro ⟨_,h₃,_,hs⟩
    exact ⟨h₃,by omega⟩
  · rintro ⟨h₃,hs⟩
    have hL : L≤2*d := by omega
    have hL' : (L:ℝ)≤2*(d:ℝ) := by exact_mod_cast hL
    have hD := hDepth L (hL'.trans hp)
    exact ⟨by omega,h₃,hD,by omega⟩

/-- The exact signed long two-arm carrier is the triangular cut
minus the fixed head. Any spurious L<3 programs lie inside the head,
provided both head dimensions are at least three. -/
theorem effective_proxy_signed_pairs_native_long
    {n K o d : ℕ} (hS : effectiveProxyMixedRetainedLengths n=Icc 3 K)
    (ho : 1≤o) (hd : 3≤d) :
    ((effectiveProxyTotalLengthPairs K o).filter
      (fun p=>p.1+p.2+o∈effectiveProxyMixedRetainedLengths n))\(range d ×ˢ range d) =
      effectiveProxyTotalLengthPairs K o\(range d ×ˢ range d) := by
  classical
  apply Finset.ext
  intro p
  simp only [Finset.mem_sdiff,Finset.mem_filter,hS,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hP,_⟩,hD⟩
    exact ⟨hP,hD⟩
  · rintro ⟨hP,hD⟩
    have hUpper := (Finset.mem_filter.mp hP).2
    have hLower : 3≤p.1+p.2+o := by
      by_contra! hh
      apply hD
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    exact ⟨⟨hP,hLower,hUpper⟩,hD⟩

#print axioms effective_proxy_signed_retained_total
#print axioms effective_proxy_signed_pairs_native_long
end
end JSP960.TrueFourCycle
