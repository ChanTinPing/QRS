module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedMask
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeCutoffSeam
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open scoped Classical BigOperators Topology
noncomputable section

/-- Size and admissibility of the exact same retained finite roster,
not of a new truncated comparison measure. -/
theorem effective_proxy_mixed_retained_size {n : ℕ} (hn : 1≤n) :
    let S := effectiveProxyMixedRetainedLengths n
    let P := effectiveProxyNativeShortCoefficient*(1+Real.log (n:ℝ))^2
    (S.card:ℝ)≤P ∧
    ∀ L∈S,∃ k : ℕ,L=k+2 ∧ 1≤k ∧ 4*L≤nativeTerminalDepth n ∧ (L:ℝ)+1≤P := by
  classical
  intro S P
  let d := effectiveProxyNativeLongRosterStart n
  let A := ((2*(300:ℝ)^2+1)/Real.log 2)
  let x := Real.log (n:ℝ)
  have hs (L : ℕ) (hL : L∈S) := (mem_filter.mp hL).2
  have hSub : S⊆range (2*d) := by
    intro L hL
    apply mem_range.mpr
    have H : L/2<d := (hs L hL).2.2
    omega
  have hA : 0≤A := by
    have := Real.log_pos (show (1:ℝ)<2 by norm_num)
    unfold A
    positivity
  have hx : 0≤x := Real.log_nonneg (by exact_mod_cast hn)
  have hd : (d:ℝ)≤A*x^2+1 := (Nat.ceil_lt_add_one (mul_nonneg hA (sq_nonneg x))).le
  have hp : 2*(d:ℝ)≤P := by
    have H₁ := mul_le_mul_of_nonneg_left (show x^2≤(1+x)^2 by nlinarith) hA
    have H₂ : 1≤(1+x)^2 := by nlinarith
    change 2*(d:ℝ)≤2*(A+1)*(1+x)^2
    nlinarith only [hd,H₁,H₂]
  constructor
  · have H := card_le_card hSub
    rw [card_range] at H
    exact (by exact_mod_cast H : (S.card:ℝ)≤2*(d:ℝ)).trans hp
  · intro L hL
    obtain ⟨h₃,hD,hK⟩ := hs L hL
    have hLen : L+1≤2*d := by omega
    exact ⟨L-2,by omega,by omega,hD,(by exact_mod_cast hLen : (L:ℝ)+1≤2*(d:ℝ)).trans hp⟩

#print axioms effective_proxy_mixed_retained_size
end
end JSP960.TrueFourCycle
