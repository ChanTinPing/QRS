module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# The terminal size of the square-free process on the hypercube

Start with no edges on the `d`-dimensional hypercube. Repeatedly choose
uniformly among the missing edges whose insertion would create no
four-cycle, and stop when this set is empty. With probability tending
to one as `d → ∞`, the final number of edges lies between fixed positive
multiples of `2^d d^(2/3) (log d)^(1/3)`.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical

namespace Response.Cube

/-- The binary strings of length `d`. -/
abbrev Vertex (d : ℕ) := Fin d → Bool

/-- An unoriented edge is represented once, by its coordinate direction
and its endpoint whose bit in that direction is zero. -/
abbrev Edge (d : ℕ) := {p : Fin d × Vertex d // p.2 p.1 = false}

variable {d : ℕ}

/-- The edge incident to `x` in direction `i`. -/
def side (x : Vertex d) (i : Fin d) : Edge d :=
  ⟨(i, Function.update x i false), by simp⟩

/-- The neighbor of `x` obtained by flipping its bit in direction `i`. -/
def flip (x : Vertex d) (i : Fin d) : Vertex d :=
  Function.update x i (!x i)

/-- No coordinate square has all four sides in `s`. Every simple
four-cycle in the cube flips two distinct coordinates alternately, so
this is exactly four-cycle avoidance. -/
def Free (s : Finset (Edge d)) : Prop :=
  ∀ (x : Vertex d) (i j : Fin d), i ≠ j →
    side x i ∈ s → side x j ∈ s →
    side (flip x i) j ∈ s → side (flip x j) i ∉ s

/-- The comparison scale, equal to `2^d d^(2/3) (log d)^(1/3)` for `d > 1`. -/
def scale (d : ℕ) : ℝ :=
  (2 : ℝ)^d * Real.exp ((2 * Real.log d + Real.log (Real.log d)) / 3)

namespace Sequential

/-- All missing edges whose insertion preserves square-freeness. -/
def legal (s : Finset (Edge d)) :=
  univ.filter fun e => e ∉ s ∧ Free (insert e s)

/-- The expected payoff after at most `N` insertions, averaging uniformly
over legal moves and returning the current payoff if there are none. -/
def expected (f : Finset (Edge d) → ℝ) : ℕ → Finset (Edge d) → ℝ
  | 0, s => f s
  | N + 1, s => if legal s = ∅ then f s else
      (∑ e ∈ legal s, expected f N (insert e s)) / (legal s).card

/-- The expected indicator of an event at termination from the empty
edge set. The total edge count is a sufficient insertion budget. -/
def probability (d : ℕ) (A : Finset (Edge d) → Prop) :=
  expected (fun s => if A s then 1 else 0) (Fintype.card (Edge d)) ∅

/-- There are constants `0 < c < C`, independent of the dimension,
such that the probability that the final edge count lies between these
multiples of the scale tends to one as `d → ∞`. -/
def JohnsonPintoSteps : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧
    Tendsto (fun d => probability d fun s =>
      c * scale d ≤ s.card ∧ (s.card : ℝ) ≤ C * scale d) atTop (nhds 1)

/-- Johnson and Pinto's conjecture for the successive uniform legal choices. -/
theorem johnson_pinto_steps : JohnsonPintoSteps := by
  sorry

end Sequential
end Response.Cube
