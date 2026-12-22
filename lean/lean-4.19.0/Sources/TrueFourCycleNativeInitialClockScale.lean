module

public import TrueFourCycleNativeInitialSeamCertificate
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

/-! The actual fixed-chart bound uses 3 colors and 16 times
the pair weight. Removing the unpaid pivot/seam before sorting
is harmless: at most three lost factors cost (D^3(m+1)^3),
with the proper all-mark factorial reinstated. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

theorem actual_initial_chart_clock_parameter
    {D : ℝ} (hD : 65536≤D) :
    let α := 48*paidWindowMass D 1
    0<α ∧ α≤1 ∧ 1/α≤D := by
  intro α
  have hD0 : 0<D := by linarith
  have hs : 0≤1+2*D := by positivity
  have hS : Real.sqrt (1+2*D)≤D/48 := by
    have hSq := Real.sq_sqrt hs
    have hDsq : 1+2*D≤(D/48)^2 := by
      nlinarith [mul_nonneg (show 0≤D-65536 by linarith) hD0.le]
    by_contra! hn
    have hPos := mul_pos (sub_pos.mpr hn) (show 0<Real.sqrt (1+2*D)+D/48 by positivity)
    nlinarith
  have hLogUpper := Real.log_le_rpow_div hs (show 0<(1/2:ℝ) by norm_num)
  rw [←Real.sqrt_eq_rpow] at hLogUpper
  have hLogLower : 1≤Real.log (1+2*D) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0<1+2*D)).mpr
    exact (le_of_lt Real.exp_one_lt_d9).trans (by linarith)
  have hForm : α=24*Real.log (1+2*D)/D := by
    unfold α paidWindowMass
    ring
  rw [hForm]
  have hPos : 0<24*Real.log (1+2*D)/D := div_pos (mul_pos (by norm_num) (by linarith)) hD0
  refine ⟨hPos,?_,?_⟩
  · apply (div_le_iff₀ hD0).mpr
    linarith
  · apply (div_le_iff₀ hPos).mpr
    rw [mul_div_cancel₀ _ hD0.ne']
    linarith

theorem actual_paid_clock_budget_with_three_omissions
    (m k : ℕ) (hKm : k≤m) (hLoss : m-k≤3)
    {D : ℝ} (hD : 65536≤D) :
    let α := 48*paidWindowMass D 1
    α^k/(k.factorial:ℝ)≤
      D^3*(((m+1:ℕ):ℝ)^3)*(α^m/(m.factorial:ℝ)) := by
  intro α
  have h := actual_initial_chart_clock_parameter hD
  change 0<α ∧ α≤1 ∧ 1/α≤D at h
  refine (remove_unpaid_mark_slots_factorial_cost m k 3 hKm hLoss h.1 h.2.1).trans ?_
  have hM : (0:ℝ)≤(m+1:ℕ) := by positivity
  have hB : ((m+1:ℕ):ℝ)/α≤D*((m+1:ℕ):ℝ) := by
    calc
      _ = (1/α)*((m+1:ℕ):ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.2.2 hM
  have hPow := pow_le_pow_left₀ (div_nonneg hM h.1.le) hB 3
  simpa only [mul_pow] using mul_le_mul_of_nonneg_right hPow
    (div_nonneg (pow_nonneg h.1.le m) (by positivity : (0:ℝ)≤(m.factorial:ℝ)))

end
end JSP960.TrueFourCycle

