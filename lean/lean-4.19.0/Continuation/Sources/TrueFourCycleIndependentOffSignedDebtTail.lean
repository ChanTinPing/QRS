module

public import TrueFourCycleIndependentOffSignedPathLedger
public import TrueFourCycleIndependentOffSplitForecastTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Classical Topology
noncomputable section

/-- A stopped ledger is first estimated in its own finite law; a later
good event is removed by a union bound, never used to condition its
martingale increments. -/
theorem off_signed_debt_prob_of_mean {X : Type*}
    (D : OutcomeLaw X) (f : X → ℝ) (hf : ∀ x, 0≤f x)
    (b : ℝ) (hb : 0<b) :
    prob D (fun x=>decide (b < f x)) ≤ mean D f / b := by
  unfold prob mean
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x hx
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg x hx)
  by_cases h : b < f x
  · have hh : (1:ℝ) ≤ f x/b := (le_div_iff₀ hb).2 (by simpa using h.le)
    simpa [bit,h] using hh
  · have hh : 0 ≤ f x/b := div_nonneg (hf x) hb.le
    simpa [bit,h] using hh

theorem off_signed_stopped_debt_tail {X : ℕ → Type*}
    (D : ∀ n,OutcomeLaw (X n)) (f : ∀ n,X n→ℝ) (b : ℕ→ℝ)
    (hf : ∀ n x,0≤f n x) (hb : ∀ᶠ n in atTop,0<b n)
    (hPaid : Tendsto (fun n=>mean (D n) (f n)/b n) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (D n) (fun x=>decide (b n < f n x))) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ hPaid
  · exact Filter.Eventually.of_forall fun n => by
      unfold prob
      apply Finset.sum_nonneg
      intro x hx
      apply mul_nonneg ((D n).weight_nonneg x hx)
      unfold bit
      split <;> norm_num
  · filter_upwards [hb] with n hn
    exact off_signed_debt_prob_of_mean (D n) (f n) (hf n) (b n) hn

end
end JSP960.TrueFourCycle
