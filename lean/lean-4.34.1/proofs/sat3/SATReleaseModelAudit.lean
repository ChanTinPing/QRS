module

public import SATReverseThresholdActual
@[expose] public section

/-! Acceptance endpoint for the original distinct-variable model.
This file is intentionally independent of certificate-generation scripts. -/
noncomputable section
open Filter Topology
namespace Response.SATModel.ReleaseAudit

theorem iidProperClauses {a : ℝ} (ha : 0 ≤ a) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 a)) :
    (∀ᶠ n in atTop, 0 < admissibleCount false n (m n)) ∧
    (a < Boundary.density →
      Tendsto (fun n => (solvedCount false n (m n) : ℝ) /
        admissibleCount false n (m n)) atTop (𝓝 1)) ∧
    (Boundary.density < a →
      Tendsto (fun n => (solvedCount false n (m n) : ℝ) /
        admissibleCount false n (m n)) atTop (𝓝 0)) :=
  Boundary.count_threshold_actual ha hm false

theorem distinctSignedClauses {a : ℝ} (ha : 0 ≤ a) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 a)) :
    (∀ᶠ n in atTop, 0 < admissibleCount true n (m n)) ∧
    (a < Boundary.density →
      Tendsto (fun n => (solvedCount true n (m n) : ℝ) /
        admissibleCount true n (m n)) atTop (𝓝 1)) ∧
    (Boundary.density < a →
      Tendsto (fun n => (solvedCount true n (m n) : ℝ) /
        admissibleCount true n (m n)) atTop (𝓝 0)) :=
  Boundary.count_threshold_actual ha hm true

theorem numericEnclosure :
    4.2667842939638 < Boundary.density ∧ Boundary.density < 4.2667842940245 :=
  Boundary.threshold_enclosure

#print axioms iidProperClauses
#print axioms distinctSignedClauses
#print axioms numericEnclosure
#print axioms Response.SATModel.Boundary.strict_threshold_actual
#print axioms Response.SATModel.Boundary.proper_floor_actual

end Response.SATModel.ReleaseAudit
