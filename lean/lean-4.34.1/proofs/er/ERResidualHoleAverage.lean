module

public import ERResidualGraphSum
public import ERResidualAddress
public import ERReportRestoredVisible
@[expose] public section

/-! Numbering-independent averages over visible free addresses. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction


variable {S : Type} [Fintype S] {H : ℕ} [NeZero H]

theorem sum_numbered (G : Graph S) (e : Fin H ≃ {x : S // ∀ z, ¬ G x z}) (f : S → ℝ) :
    (H : ℝ) * avg (uniform (Fin H)) (fun i => f (e i).val) = holeSum G f := by
  rw [holeSum, ← sum_filter, sum_subtype (p := fun x => ∀ z, ¬ G x z) _ (by simp),
    ← e.sum_comp]
  simp only [avg,Probe.uniform,Fintype.card_fin,← mul_sum,← mul_assoc,
    mul_inv_cancel₀ (show (H : ℝ) ≠ 0 by exact_mod_cast NeZero.ne H),one_mul]

theorem sum_graphDraw {T : ℕ} {Y A : Type} [Nonempty S]
    (o : PhysicalRecord T Y S A)
    (hc : Fintype.card {x : S // ∀ z, ¬ o.2.1 x z} = H) (f : S → ℝ) :
    (H : ℝ) * avg (graphDraw H o) f = holeSum o.2.1 f := by
  have eq := (Fintype.card_fin H).trans hc.symm
  rw [graphDraw,avg_push]
  simp only [graphHole,dite_eq_left eq]
  exact sum_numbered o.2.1 (Fintype.equivOfCardEq eq) f

#print axioms sum_graphDraw
end Response.ERLower.Macro
