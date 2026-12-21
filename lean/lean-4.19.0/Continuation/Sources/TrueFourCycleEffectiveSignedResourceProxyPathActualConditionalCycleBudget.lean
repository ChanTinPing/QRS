module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualConditionalCycleLower
public import TrueFourCycleEffectiveSignedResourceProxyPathActualTerminalGradientPairing
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section
open Filter
open scoped Topology
open JSP960.TerminalDegreeAdaptive

/-- Absorb both conditional-marginal costs at the actual centered-four-cycle scale. -/
theorem effective_proxy_conditional_cycle_budget
    {v C ε : ℝ} (hv : 0 ≤ v) (hC : 0 ≤ C) (hε : 0 < ε)
    (hvSmall : 4*v < terminalUniformDegreeExponent/2) :
    ∀ᶠ n : ℕ in atTop, ∀ L S : ℝ,
      L ≤ (n:ℝ)^(1/1000+7/8:ℝ)+4455*(n:ℝ)^(1+4*v) →
      S ≤ (ε/156)*(n:ℝ) →
      C*Real.sqrt (n:ℝ)*nativePrefixCenterRadius n*L + 78*Real.sqrt (n:ℝ)*S
        ≤ ε*(n:ℝ)^(3/2:ℝ) := by
  let b := terminalUniformDegreeExponent/2
  have hcast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hlim := (((tendsto_rpow_neg_atTop (sub_pos.mpr hvSmall)).comp hcast).const_mul (4456*C))
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const (show 0 < ε/2 by linarith),
    eventually_ge_atTop (1:ℕ)] with n hsmall hn
  intro L S hL hS
  let N := (n:ℝ)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hL' : L ≤ 4456*N^(1+4*v) := by
    have H := Real.rpow_le_rpow_of_exponent_le hN
      (show (1/1000+7/8:ℝ) ≤ 1+4*v by linarith)
    exact hL.trans (by linarith only [H])
  have hAlg : C*Real.sqrt N*nativePrefixCenterRadius n*(4456*N^(1+4*v)) =
      ((4456*C)*N^(-(b-4*v)))*N^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    change C*N^(1/2:ℝ)*N^(-b)*(4456*N^(1+4*v))=_
    calc
      _ = (4456*C)*(N^(1/2:ℝ)*N^(-b)*N^(1+4*v)) := by ring
      _ = _ := by simp only [mul_assoc,←Real.rpow_add hNp]; congr 2; ring
  have hLfinal : C*Real.sqrt N*nativePrefixCenterRadius n*L ≤ (ε/2)*N^(3/2:ℝ) := by
    exact (mul_le_mul_of_nonneg_left hL' (by unfold nativePrefixCenterRadius; positivity)).trans
      (hAlg.le.trans (mul_le_mul_of_nonneg_right hsmall (by positivity)))
  have hSfinal : 78*Real.sqrt N*S ≤ (ε/2)*N^(3/2:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (ε/2)*(N^(1/2:ℝ)*N^(1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [←Real.rpow_add hNp]; norm_num
  linarith only [hLfinal,hSfinal]

end
end JSP960.TrueFourCycle
