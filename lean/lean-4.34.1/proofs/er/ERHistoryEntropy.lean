module

public import ERHistoryBlend
@[expose] public section

/-! Independent histories contribute a linear term which cancels
between the star and the edge. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

theorem bare_cost (n : ℕ) :
    priorCost (bare H n) = n * priorCost H.ν := by
  change (∑ w : Fin n → H.J, SATGraph.cash (∏ i, H.ν.w (w i))) = _
  simp_rw [cash_factor]
  rw [sum_comm]
  have eq (b : Fin n) :
      (∑ w : Fin n → H.J, ∏ i, if i=b then SATGraph.cash (H.ν.w (w i)) else H.ν.w (w i)) =
      priorCost H.ν := by
    rw [← Fintype.prod_sum (fun i : Fin n => fun x => if i=b then SATGraph.cash (H.ν.w x) else H.ν.w x)]
    rw [prod_eq_single b]
    · simp [priorCost]
    · intro i _ ne
      simp [ne,H.ν.total]
    · simp
  simp [eq]

#print axioms bare_cost
end Response.ERLower.WordKernel
