module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# The typical chromatic number of a uniform simple regular graph

For each sufficiently large fixed palette the locator picks a single
degree at which a warning fixed-point sign is needed. For each sufficiently
large fixed degree the resulting rule gives one chromatic number with
probability tending to one along all admissible graph orders.
-/

noncomputable section
open SimpleGraph Filter Real
open scoped Classical Topology
namespace Palomar.Regular

/-- Graph orders tending to infinity with an even number of incident edge ends. -/
def admissible (d : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {n | Even (d*n)}

/-- The finite sample space of simple labelled graphs of degree d on n vertices. -/
def sample (d n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G => G.IsRegularOfDegree d

/-- Uniform probability that the graph is colourable with k colours. -/
def cdf (d k n : ℕ) : ℝ :=
  ((sample d n).filter fun G => G.Colorable k).card / ((sample d n).card : ℝ)

/-- Uniform probability of chromatic number exactly k. For empty sample spaces the quotient is zero. -/
def mass (d k n : ℕ) : ℝ :=
  ((sample d n).filter fun G => G.chromaticNumber = ↑k).card / ((sample d n).card : ℝ)

def ratio (x : ℝ) := x^2 / (x^2 - x + 1)
def centre (x : ℝ) := 2 * log x / log (ratio x) + 1/2
def locator (k : ℕ) : ℕ := ⌈centre (↑(k-1 : ℕ))⌉₊

/-- The least palette of at least three whose locator covers the degree. -/
noncomputable def chosen (d : ℕ) : ℕ := sInf {k : ℕ | 3 ≤ k ∧ d ≤ locator k}

/-- Probability all r designated colours have been hit in j independent inputs,
with each designated colour having probability p in an input. -/
def hit (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | r+1, j+1 => (1 - (r+1 : ℝ)*p) * hit p (r+1) j + (r+1 : ℝ)*p * hit p r j

def Z (p : ℝ) (k j : ℕ) := 1 - hit p k j
def Y (p : ℝ) (k j : ℕ) := Z p k j - k * (hit p (k-1) j - hit p k j)
def q (p : ℝ) (k : ℕ) := 1 - k*p^2

def endpoint (r : ℕ) (c : ℝ) := (1-c/(r-1:ℝ))/r

/-- The root uses the probability p of each individual colour. The wildcard
probability is 1-k*p, so the endpoint ordering is reversed. -/
def warningRoot (k d : ℕ) (p : ℝ) : Prop :=
  p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧
  0 < Z p k (d-1) ∧ (1-k*p) = Y p k (d-1) / Z p k (d-1) ∧
  Z p k d ^ 2 ≠ q p k ^ d

/-- At the locator, the square of the vertex factor exceeds the edge factor raised to the degree. -/
def positiveAt (k : ℕ) : Prop :=
  ∃ p, warningRoot k (locator k) p ∧ q p k ^ locator k < Z p k (locator k) ^ 2

/-- Start at the least palette j ≥ 3 with locator at least d, and add one
colour exactly when d is the locator and the score is negative. -/
def exactAnswer (d : ℕ) : ℕ :=
  if d = locator (chosen d) ∧ ¬positiveAt (chosen d) then chosen d+1 else chosen d

end Palomar.Regular
