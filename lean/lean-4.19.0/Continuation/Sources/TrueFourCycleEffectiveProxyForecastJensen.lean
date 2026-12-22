module

public import TerminalDegreeLateEnergyCenter
public import BookSingleSurvivalPrefixMixture
@[expose] public section

/-! A same-prefix forecast energy bound. Nothing here takes a
conditional expectation of a high-probability statement. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators
noncomputable section

theorem effective_proxy_mean_square_le {Ω : Type*} (P : OutcomeLaw Ω)
    (x : Ω → ℝ) : (mean P x)^2 ≤ mean P (fun ω => (x ω)^2) := by
  let μ := mean P x
  have hnon : 0 ≤ mean P (fun ω => (x ω-μ)^2) := by
    unfold mean
    exact sum_nonneg fun ω hw => mul_nonneg (P.weight_nonneg ω hw) (sq_nonneg _)
  have hvar :
      mean P (fun ω => (x ω-μ)^2) =
        mean P (fun ω => (x ω)^2) - 2*μ*mean P x + μ^2 := by
    unfold mean
    calc
      _ = ∑ ω ∈ P.outcomes,
          (P.weight ω*(x ω)^2 - (2*μ)*(P.weight ω*x ω) + P.weight ω*μ^2) := by
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,P.total,one_mul]
  rw [hvar] at hnon
  change 0 ≤ mean P (fun ω => (x ω)^2) - 2*μ*μ + μ^2 at hnon
  change μ^2 ≤ _
  linarith

theorem effective_proxy_mean_degree_square_le {Ω V : Type*} [Fintype V]
    (P : OutcomeLaw Ω) (D : Ω → V → ℝ) (Q : V → ℝ) :
    (∑ v,(mean P (fun ω => D ω v)-Q v)^2) ≤
      mean P (fun ω => ∑ v,(D ω v-Q v)^2) := by
  classical
  have hshift (v : V) :
      mean P (fun ω => D ω v-Q v)=mean P (fun ω => D ω v)-Q v := by
    unfold mean
    simp only [mul_sub,sum_sub_distrib,←sum_mul,P.total,one_mul]
  calc
    _ = ∑ v,(mean P (fun ω => D ω v-Q v))^2 := sum_congr rfl (fun v _ => by rw [hshift])
    _ ≤ ∑ v,mean P (fun ω => (D ω v-Q v)^2) :=
      sum_le_sum fun v _ => effective_proxy_mean_square_le P _
    _ = _ := by
      unfold mean
      simp only [mul_sum]
      exact sum_comm

theorem effective_proxy_forecast_private_energy_le {V : Type*} [Fintype V] [Nonempty V]
    (M Q : V → ℝ) :
    (∑ v,(Q v-terminalVectorMean M)^2) ≤
      terminalVectorEnergy Q + ∑ v,(M v-Q v)^2 := by
  classical
  let E := fun v => M v-Q v
  have hmean : terminalVectorMean E=terminalVectorMean M-terminalVectorMean Q := by
    unfold terminalVectorMean E
    rw [sum_sub_distrib,sub_div]
  have hU : 0 ≤ terminalVectorEnergy E :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [terminal_vector_energy_minimum Q (terminalVectorMean M)]
  have H := terminal_vector_energy_minimum E 0
  rw [hmean,sub_zero] at H
  change (∑ v,(E v-0)^2)=_ at H
  simp only [sub_zero] at H
  change _ ≤ terminalVectorEnergy Q+∑ v,(E v)^2
  rw [H]
  rw [show (terminalVectorMean Q-terminalVectorMean M)^2 =
    (terminalVectorMean M-terminalVectorMean Q)^2 by ring]
  linarith only [hU]

/-- Conditional row prediction at any reached graph: combine finite
Jensen with a scalar energy around the common conditional mean. -/
theorem effective_proxy_forecast_private_energy_at_law {Ω V : Type*} [Fintype V] [Nonempty V]
    (P : OutcomeLaw Ω) (D : Ω → V → ℝ) (Q : V → ℝ) :
    let M := fun v => mean P (fun ω => D ω v)
    (∑ v,(Q v-terminalVectorMean M)^2) ≤
      terminalVectorEnergy Q + mean P (fun ω => ∑ v,(D ω v-Q v)^2) := by
  intro M
  exact (effective_proxy_forecast_private_energy_le M Q).trans
    (add_le_add_right (effective_proxy_mean_degree_square_le P D Q) _)

end
end JSP960.TrueFourCycle
