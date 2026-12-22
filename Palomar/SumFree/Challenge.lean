module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

/-!
# The terminal size of the random greedy sum-free process

Start from the empty set in the cyclic group of order `2n`. At each step
choose uniformly among the unused residues whose insertion preserves
sum-freeness. Stop when there is no such residue. The terminal size,
divided by `√(n log n)`, converges in probability to `√(2/3)`.
-/

@[expose] public section

namespace Response.SumFree

open Finset Filter
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A sum-free set contains no solution to `a + b = c`, including `a = b`. -/
def Legal (s : Finset G) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a + b ∉ s

open scoped Classical in
/-- Every unused element whose insertion preserves sum-freeness. -/
def available (s : Finset G) : Finset G :=
  univ.filter (fun x => x ∉ s ∧ Legal (insert x s))

/-- Expected payoff after one uniform legal insertion, with terminal states absorbing. -/
def step (s : Finset G) (f : Finset G → ℝ) : ℝ :=
  if available s = ∅ then f s
  else (∑ x ∈ available s, f (insert x s)) / (available s).card

/-- Iterate the one-step expected payoff for the given number of steps. -/
def run (f : Finset G → ℝ) : ℕ → Finset G → ℝ
  | 0, s => f s
  | k + 1, s => step s (run f k)

/-- The expected terminal indicator of an event when starting at `s`.
A step either adds a new element or stays at a terminal state, so the
group cardinality is a sufficient step budget. -/
def terminalProb (s : Finset G) (p : Finset G → Prop) : ℝ := by
  classical
  exact run (fun t => if p t then 1 else 0) (Fintype.card G) s

/-- For each fixed positive tolerance, the probability of a normalized
terminal size differing from `√(2/3)` by at least that tolerance tends to zero.
Writing `n = k + 1` ranges over all positive half-orders. -/
def Bennett : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k : ℕ =>
      let n := k + 1
      terminalProb (∅ : Finset (ZMod (2 * n)))
        (fun s => |(s.card : ℝ) / Real.sqrt (n * Real.log n) - Real.sqrt (2 / 3)| ≥ ε))
      atTop (nhds 0)

/-- The even cyclic case of Bennett's conjecture. -/
theorem bennett : Bennett := by
  sorry

end
end Response.SumFree
