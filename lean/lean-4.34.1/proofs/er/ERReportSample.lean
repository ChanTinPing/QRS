module

public import ERReportHole
@[expose] public section

/-! Exact Palm sampling of one physical socket kept as a hole. The
degree-bearing hidden object and any subsequent bounded test are not
assumed independent of its nominated root. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S] [Nonempty S]
  {rev : A → A} {m h H : ℕ} [NeZero H]
  (B : SingleStage rev Z Y S m h H)

instance physicalHole_nonempty (w : B.Hidden) : Nonempty {s : S // (B.state w).Hole s} := by
  apply Fintype.card_pos_iff.mp
  simpa only [B.holes_correct] using NeZero.pos H

/-- Conditioning a uniform physical socket to be a hole only tilts the
visible root: the total probability `H / |S|` is independent of the
hidden draw, because the actual pairing has exactly H holes. -/
theorem uniform_root_hole_read (w : B.Hidden) (f : S → ℝ) :
    avg (uniform S) (fun s => if (B.state w).Hole s then f s else 0) =
      (H : ℝ) / Fintype.card S *
        avg (uniform {s : S // (B.state w).Hole s}) (fun s => f s.val) := by
  have hH : (H : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne H
  change ((∑ s : S, (Fintype.card S : ℝ)⁻¹ * (if (B.state w).Hole s then f s else 0))) =
    (H : ℝ) / Fintype.card S *
      (∑ s : {s : S // (B.state w).Hole s}, (↑(Fintype.card {s : S // (B.state w).Hole s}) : ℝ)⁻¹ * f s.val)
  rw [← Finset.mul_sum, ← Finset.mul_sum, B.holes_correct, ← sum_filter,
    ← Finset.sum_subtype_eq_sum_filter]
  field_simp
  simp

theorem original_root_mass (f : B.Hidden → S → ℝ) :
    avg B.original (fun w => avg (uniform S) (fun s => if (B.state w).Hole s then f w s else 0)) =
      ((H : ℝ) / Fintype.card S) *
        avg B.original (fun w => avg (uniform {s : S // (B.state w).Hole s}) (fun s => f w s.val)) := by
  simp_rw [uniform_root_hole_read B, Probe.scale]

variable [Fintype Y]

/-- The very same experiment can draw the visible row, then its hidden
posterior. The test may include the observable row and any further
query history. -/
theorem row_root_mass (f : Y × Graph S → B.Hidden → S → ℝ) :
    avg B.rowLaw (fun y => avg (B.posterior y) (fun w =>
      avg (uniform S) (fun s => if (B.state w.val).Hole s then f y.val w.val s else 0))) =
      ((H : ℝ) / Fintype.card S) * avg B.original (fun w =>
        avg (uniform {s : S // (B.state w).Hole s}) (fun s => f (B.seen w) w s.val)) := by
  have h := B.actual_row_average (fun y w => avg (uniform S)
    (fun s => if (B.state w).Hole s then f y w s else 0))
  exact h.trans (original_root_mass B (fun w => f (B.seen w) w))

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.original_root_mass
#print axioms Response.ERLower.ReportFixed.row_root_mass
