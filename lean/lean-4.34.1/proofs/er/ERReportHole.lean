module

public import ERReportHistory
public import Response.ERLower.CutHole
@[expose] public section

/-! Quantify the reweighting by conditioning on the *named* physical
hole, before cutting the actual star. The exceptional-stock error is
charged at the real conditioning scale. -/

open scoped BigOperators Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {X : Type} [Fintype X]

/-- Comparing a normalized likelihood tilt to the unconditioned input.
The denominator is the true probability of selection. -/
theorem normalizedTilt_bound (q : Probe.Law X) (r f : X → ℝ) (c B : ℝ)
    (hR : 0 < avg q r) (hf : ∀ x, |f x| ≤ B) :
    |avg q (fun x => r x * f x) / avg q r - avg q f| ≤
      2 * B * avg q (fun x => |r x - c|) / avg q r := by
  have hbf : |avg q f| ≤ B :=
    (abs_avg q f).trans ((Probe.mono q hf).trans_eq (avg_const q B))
  have e : avg q (fun x => r x * f x) - avg q r * avg q f =
      avg q (fun x => (r x - c) * (f x - avg q f)) := by
    have h (x : X) : (r x - c) * (f x - avg q f) =
        r x * f x - avg q f * r x - c * f x + c * avg q f := by ring
    simp_rw [h]
    simp only [Probe.add, Response.SATGraph.avg_sub, Probe.scale, Probe.avg_const]
    ring
  rw [div_sub' hR.ne', abs_div, abs_of_pos hR, e]
  apply div_le_div_of_nonneg_right _ hR.le
  refine (abs_avg q _).trans ?_
  rw [← Probe.scale]
  apply Probe.mono
  intro x
  rw [abs_mul, mul_comm (2 * B)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith only [hf x, hbf])

/-- A good-stock relative error and exceptional-stock probability are
separate: the latter cannot use the near-hole discount. -/
theorem likelihoodAbs_le (q : Probe.Law X) (r : X → ℝ) (good : X → Prop)
    {c ε : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ ε)
    (hr : ∀ x, r x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, good x → |r x - c| ≤ c * ε) :
    avg q (fun x => |r x - c|) ≤ c * ε + avg q (fun x => if good x then (0:ℝ) else 1) := by
  rw [← avg_const q (c * ε), ← Probe.add]
  apply Probe.mono
  intro x
  by_cases h : good x
  · simpa [h] using hg x h
  · rw [ite_eq_right h]
    have d : |r x - c| ≤ 1 := abs_le.mpr ⟨by linarith [(hr x).1,hc.2],
      by linarith [(hr x).2,hc.1]⟩
    exact d.trans (by linarith [mul_nonneg hc.1 he])

variable {A S : Type} [Fintype A] [Fintype S] {rev : A → A}
  (q : Probe.Law X) (word : X → S → A) (stock : X → A → ℕ)
  [∀ x, Nonempty (Pool rev (word x) (stock x))]
  (i : S)
  (hr : Function.Involutive rev)

def namedHoleRate (x : X) : ℝ :=
  (stock x (word x i) : ℝ) / Fintype.card {s : S // word x s = word x i}

def namedHoleMass (f : X → ℝ) : ℝ :=
  avg q (fun x => avg (uniform (Pool rev (word x) (stock x)))
    (fun M => if M.val.Hole i then f x else 0))

include hr in
theorem namedHoleMass_exact (f : X → ℝ) :
    namedHoleMass (rev := rev) q word stock i f = avg q (fun x => namedHoleRate word stock i x * f x) := by
  unfold namedHoleMass
  apply congrArg (avg q)
  funext x
  have h (M : Pool rev (word x) (stock x)) :
      (if M.val.Hole i then f x else 0) = (if M.val.Hole i then (1:ℝ) else 0) * f x := by
    split <;> simp_all
  simp_rw [h]
  rw [Probe.scale_right, Response.ERLower.one_hole_probability hr i]
  rfl

include hr in
/-- The true conditional hidden expectation before the physical cut can
replace the unconditional input at this paid, normalized tariff. -/
theorem namedHole_bias (f : X → ℝ) (c B : ℝ)
    (he : 0 < avg q (namedHoleRate word stock i)) (hf : ∀ x, |f x| ≤ B) :
    |namedHoleMass (rev := rev) q word stock i f / namedHoleMass (rev := rev) q word stock i (fun _ => 1) - avg q f| ≤
      2 * B * avg q (fun x => |namedHoleRate word stock i x - c|) /
        avg q (namedHoleRate word stock i) := by
  rw [namedHoleMass_exact (rev := rev) q word stock i hr, namedHoleMass_exact (rev := rev) q word stock i hr]
  simp only [mul_one]
  exact normalizedTilt_bound q (namedHoleRate word stock i) f c B he hf

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.namedHoleMass_exact
#print axioms Response.ERLower.ReportFixed.namedHole_bias
