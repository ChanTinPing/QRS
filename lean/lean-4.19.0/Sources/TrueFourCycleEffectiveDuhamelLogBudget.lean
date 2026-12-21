module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology
noncomputable section

/-- A normalized physical horizon O(log n) loses at most half of any
fixed spectral power, and the remaining exponential cost is bounded. -/
theorem effective_duhamel_eventual_log_budget {g H : ℝ} (hg : 0<g) (hH : 0<H) :
    ∃ J : ℕ, 1≤(g/2)*(J:ℝ) ∧
      ∀ᶠ n : ℝ in atTop, ∀ S δ : ℝ,
        0≤S → S≤H*Real.log n → 0≤δ → δ≤n^(-g) →
        S*δ≤n^(-(g/2)) ∧ S*δ≤Real.log 2 := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (1/(g/2))
  refine ⟨J, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0<g/2)).mp hJ
  have hLog := (isLittleO_log_rpow_atTop (show 0<g/2 by positivity)).def (inv_pos.mpr hH)
  have hDecay := (tendsto_rpow_neg_atTop (show 0<g/2 by positivity)).eventually_le_const
    (show 0<Real.log 2 from Real.log_pos (by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),hLog,hDecay] with n hn hLogn hDec
  intro S δ hS hS' hδ hδ'
  have hn0 : 0<n := zero_lt_one.trans_le hn
  have hLogn' : Real.log n≤H⁻¹*n^(g/2) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn),
      abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hLogn
  have h1 : S≤n^(g/2) := by
    refine hS'.trans ((mul_le_mul_of_nonneg_left hLogn' hH.le).trans_eq ?_)
    rw [←mul_assoc,mul_inv_cancel₀ hH.ne',one_mul]
  have h2 : S*δ≤n^(-(g/2)) := by
    refine (mul_le_mul h1 hδ' hδ (Real.rpow_nonneg hn0.le _)).trans_eq ?_
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  exact ⟨h2,h2.trans hDec⟩

#print axioms effective_duhamel_eventual_log_budget
end
end JSP960.TrueFourCycle
