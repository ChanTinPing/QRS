module

public import SATReverseModel
public import SATDotSelectedActual
@[expose] public section

/-!
# The strict random 3-SAT threshold

The same selected prior is used on both sides. Its score certificate, the
finite planted realization and the transfer from small expected violations
are all theorems in this dependency closure. No numerical or graph oracle is
an argument of any theorem below. The limit at equality is not addressed.
-/
noncomputable section
namespace Response.SATModel.Boundary
open Filter Topology

/-- The decimal enclosure names an interval, not the definition of the zero. -/
theorem threshold_enclosure : 4.2667842939638 < density ∧ density < 4.2667842940245 :=
  density_range

theorem strict_threshold_actual {a : ℝ} {m : ℕ → ℕ} (ha : 0 ≤ a)
    (hm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 a)) :
    (a < density → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1)) ∧
    (density < a → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0)) :=
  threshold_of_stationary_bill SATSign.selected_stationary_bill ha hm

/-- Each clause has three distinct variable names. When u = true, even the
same signed clause in a different order is excluded. -/
theorem proper_floor_actual {a : ℝ} (ha : 0 ≤ a) (u : Bool) :
    (a < density → Tendsto (fun n => properSat u n ⌊a*n⌋₊) atTop (𝓝 1)) ∧
    (density < a → Tendsto (fun n => properSat u n ⌊a*n⌋₊) atTop (𝓝 0)) :=
  proper_floor_of_stationary_bill SATSign.selected_stationary_bill ha u

theorem count_threshold_actual {a : ℝ} {m : ℕ → ℕ} (ha : 0 ≤ a)
    (hm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 a)) (u : Bool) :
    (∀ᶠ n in atTop, 0 < admissibleCount u n (m n)) ∧
    (a < density → Tendsto (fun n => (solvedCount u n (m n) : ℝ) /
      admissibleCount u n (m n)) atTop (𝓝 1)) ∧
    (density < a → Tendsto (fun n => (solvedCount u n (m n) : ℝ) /
      admissibleCount u n (m n)) atTop (𝓝 0)) := by
  have h := strict_threshold_actual ha hm
  refine ⟨admissibleCount_eventually_positive hm u, fun hl => ?_, fun hu => ?_⟩
  · simpa only [properSat_count] using (h.1 hl).2 u
  · simpa only [properSat_count] using (h.2 hu).2 u

#print axioms threshold_enclosure
#print axioms strict_threshold_actual
#print axioms proper_floor_actual
#print axioms count_threshold_actual
end Response.SATModel.Boundary
