module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# The Zigzag Conjecture for the chromatic number of G(n, 1/2)

A simple labelled graph with edge probability one half is uniform over
all subsets of the unordered pairs. Its chromatic-number window is governed
by the expected number of independent sets at the size given by the usual
first-moment location. The two bounds take the limit along the full sequence
of graph orders.
-/

noncomputable section
open Finset Filter Real
open scoped Classical Topology

namespace Response.ER
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
def pairs (n : ℕ) : Edges n := univ.filter fun e => e.1 < e.2
def proper {n : ℕ} (k : ℕ) (s : Edges n) :=
  ∃ c : Fin n → Fin k, ∀ e ∈ s, c e.1 ≠ c e.2
end Response.ER

namespace Response.Zigzag
open ER (pairs proper)

/-- The sample points are all undirected simple graphs on Fin n. -/
abbrev Graph (n : ℕ) := ↥(pairs n).powerset
variable {n : ℕ}

instance (n : ℕ) : Nonempty (Graph n) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩

theorem identity_colouring (G : Graph n) : ∃ k, proper k G.val := by
  refine ⟨n,id,fun e he => ?_⟩
  exact (mem_filter.mp (mem_powerset.mp G.property he)).2.ne

def chi (G : Graph n) := Nat.find (identity_colouring G)

/-- Uniform probability of a predicate on the original chromatic number. -/
def prob (n : ℕ) (p : ℝ → Prop) : ℝ :=
  ((univ.filter fun G : Graph n => p (chi G)).card:ℝ) / Fintype.card (Graph n)

def logTwo (x : ℝ) := log x / log 2
def alphaZero (n : ℕ) := 2 * logTwo n - 2 * logTwo (logTwo n) + 2 * logTwo (exp 1 / 2) + 1

/-- The first-moment location for the size of a largest independent set. -/
def cap (n : ℕ) := ⌊alphaZero n⌋₊

/-- Expected number of independent sets of size j. -/
def expected (n j : ℕ) := (n.choose j : ℝ) / 2^(j.choose 2)

def theta (n : ℕ) := log (expected n (cap n)) / log n
def zig (t : ℝ) := max t (1-t) / 2
def width (n : ℕ) (s : ℝ) := (n : ℝ) ^ (zig (theta n) + s)
def median (n : ℕ) (m : ℝ) :=
  1/2 ≤ prob n (· ≤ m) ∧ 1/2 ≤ prob n (m ≤ ·)

/-- There are deterministic medians and a vanishing exponent error for the concentration window. -/
def Upper : Prop :=
  ∃ m η : ℕ → ℝ, (∀ n, median n (m n)) ∧ Tendsto η atTop (𝓝 0) ∧
    Tendsto (fun n => prob n (fun x => |x - m n| ≤ width n (η n))) atTop (𝓝 1)

/-- Every sequence of closed intervals at polynomially smaller width has vanishing mass. -/
def Lower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℝ,
    Tendsto (fun n => prob n (fun x => x ∈ Set.Icc (a n) (a n + width n (-ε)))) atTop (𝓝 0)

def Conjecture10 : Prop := Upper ∧ Lower

/-- The median window and the interval anti-concentration bound, both
for the chromatic number under the original uniform graph law. -/
theorem conjecture10 : Conjecture10 := by
  sorry

end Response.Zigzag
