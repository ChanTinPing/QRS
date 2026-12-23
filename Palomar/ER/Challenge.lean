module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# The large fixed-palette Erdős–Rényi colourability threshold

The threshold is the infimum of the positive real densities at which some
probability law on the closed unit interval gives a strictly negative
variational score. At the threshold the minimum is zero. A law describes
the wildcard probability of an incoming warning, with the remaining mass
uniform over the palette. The same threshold governs both the independent-edge
and the fixed-size models, taking the graph-order limit with the density and
palette fixed.
-/

noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory Real
open Set (Icc Ioo)
open scoped NNReal ENNReal Topology
namespace Palomar.ER

/-- An unordered labelled edge is represented once, by its strictly increasing pair. -/
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
def pairs (n : ℕ) : Edges n := univ.filter fun e => e.1 < e.2
def weight {n : ℕ} (p : ℝ) (s : Edges n) :=
  (∏ _e ∈ s, p) * ∏ _e ∈ pairs n \ s, (1-p)
def proper {n : ℕ} (k : ℕ) (s : Edges n) :=
  ∃ c : Fin n → Fin k, ∀ e ∈ s, c e.1 ≠ c e.2

open scoped Classical in
/-- Probability of a proper colouring in the independent-edge model. Clipping
the edge probability has no effect for all sufficiently large orders at fixed density. -/
def colorProb (k n : ℕ) (d : ℝ) : ℝ :=
  ∑ s ∈ (pairs n).powerset, if proper k s then weight (min 1 (max 0 (d/n))) s else 0

/-- States record exactly the colours absent from the messages read so far. -/
abbrev State (k : ℕ) := Finset (Fin k)
def step (u : ℝ) (f : State k → ℝ) (s : State k) : ℝ :=
  u * f s + (1 - u) / k * ∑ c : Fin k, f (s.erase c)

def eval : List ℝ → (State k → ℝ) → ℝ
  | [], f => f univ
  | u :: us, f => eval us (step u f)

def live (s : State k) : ℝ := if s.card = 0 then 0 else 1
def many (s : State k) : ℝ := if 2 ≤ s.card then 1 else 0
def Z (k : ℕ) (us : List ℝ) := eval us (@live k)
def Y (k : ℕ) (us : List ℝ) := eval us (@many k)
def beta (k : ℕ) (us : List ℝ) := Y k us / Z k us
def q (k : ℕ) (u v : ℝ) := 1 - (1-u)*(1-v)/k

abbrev UnitInterval := Set.Icc (0:ℝ) 1
abbrev Law := ProbabilityMeasure UnitInterval

def listLaw (P : Law) (j : ℕ) : Measure (Fin j → UnitInterval) :=
  Measure.pi fun _ => P.toMeasure

def inputs {j : ℕ} (u : Fin j → UnitInterval) := List.ofFn fun i => (u i : ℝ)
def poissonMass (d : ℝ) (j : ℕ) := exp (-d) * d^j / j.factorial

/-- Poisson vertex term minus the correction for counting each edge from both endpoints. -/
def phi (k : ℕ) (d : ℝ) (P : Law) : ℝ :=
  (∑' j : ℕ, poissonMass d j *
    ∫ u, log (Z k (inputs u)) ∂(listLaw P j)) -
    d / 2 * ∫ uv, log (q k uv.1 uv.2) ∂(P.toMeasure.prod P.toMeasure)

/-- Infimum over positive real densities with a negative test law, ranging over all laws. -/
def threshold (k : ℕ) := sInf {d : ℝ | 0 < d ∧ ∃ P : Law, phi k d P < 0}

def strictSides (k : ℕ) (t : ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d →
    (d < t → Tendsto (fun n => colorProb k n d) atTop (𝓝 1)) ∧
    (t < d → Tendsto (fun n => colorProb k n d) atTop (𝓝 0))

def largeColourThreshold : Prop :=
  ∀ᶠ k : ℕ in atTop, strictSides k (threshold k)


/-- The new wildcard probability, written with a range constraint for
all inputs. When the palette has at least two colours, the untruncated
probability already belongs to the unit interval. -/
def message (k : ℕ) {j : ℕ} (u : Fin j → UnitInterval) : UnitInterval :=
  let p := beta k (inputs u)
  ⟨min 1 (max 0 p), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Draw the Poisson number of inputs, then apply the warning update. -/
def outputMeasure (k : ℕ) (d : ℝ) (P : Law) : Measure UnitInterval :=
  Measure.sum fun j => ENNReal.ofReal (poissonMass d j) •
    (listLaw P j).map (@message k j)

/-- The warning update as a probability law, with an explicit proof of
normalization for the given palette and density. -/
def transform (k : ℕ) (d : ℝ) (hnorm : ∀ P : Law, IsProbabilityMeasure (outputMeasure k d P))
    (P : Law) : Law :=
  ⟨outputMeasure k d P, hnorm P⟩

def origin : UnitInterval := ⟨0,le_rfl,zero_le_one⟩

def hard : Law := ⟨Measure.dirac origin, inferInstance⟩

def wild (P : Law) := ∫ u, (u:ℝ) ∂P.toMeasure

def left (k : ℕ) := (2*(k:ℝ)-1)*log k-2
def right (k : ℕ) := (2*(k:ℝ)-1)*log k
def tests (k : ℕ) := {P : Law | wild P ≤ 2/((k:ℝ)-1)}
def score (k : ℕ) (d : ℝ) := sInf (phi k d '' tests k)

open scoped Classical in
def coloursBetween (a b n : ℕ) (d : ℝ) : ℝ :=
  ∑ s ∈ (pairs n).powerset, if ¬ proper a s ∧ proper b s
    then weight (min 1 (max 0 (d/n))) s else 0

open scoped Classical in
def good (k : ℕ) {n : ℕ} (s : Edges n) := if proper k s then (1:ℝ) else 0

namespace Fixed

variable {I : Type} [DecidableEq I] (s : Finset I) {a b : ℕ}

def atSize (f : Finset I → ℝ) (k : ℕ) :=
  (∑ t ∈ powersetCard k s, f t) / s.card.choose k

/-- Uniform colourability probability with exactly the natural floor of d*n/2 edges. -/
def chance (k n : ℕ) (d : ℝ) := atSize (pairs n) (good k) ⌊d*n/2⌋₊

end Fixed

/-- The chromatic number is in (k+1,k+2] strictly between the two
consecutive thresholds and in (k,k+2] at the lower threshold. -/
def location (d : ℝ) (k : ℕ) :=
  threshold (k+1) ≤ d ∧ d < threshold (k+2) ∧
  (threshold (k+1) < d →
    Tendsto (fun n => coloursBetween (k+1) (k+2) n d) atTop (𝓝 1)) ∧
  (threshold (k+1) = d →
    Tendsto (fun n => coloursBetween k (k+2) n d) atTop (𝓝 1))

def fixedSides (k : ℕ) :=
  ∀ d : ℝ, 0 ≤ d →
    (d < threshold k → Tendsto (fun n => Fixed.chance k n d) atTop (𝓝 1)) ∧
    (threshold k < d → Tendsto (fun n => Fixed.chance k n d) atTop (𝓝 0))


/-- The warning update has exactly one fixed law of mean at most
1/(k-1) in the stated density window. Iteration from all-hard messages
converges to it. Its score or zero, whichever is smaller, is the full
variational minimum. -/
theorem variational_branch {k : ℕ} {d : ℝ} (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (hd : d ∈ Icc (left k) (right k)) :
    ∃ _ : 0 < d, ∃ hnorm : ∀ Q : Law, IsProbabilityMeasure (outputMeasure k d Q), ∃ P : Law,
      (∀ Q : Law, (wild Q ≤ 1/((k:ℝ)-1) ∧ Q = transform k d hnorm Q) ↔ Q = P) ∧
      Tendsto (fun n : ℕ => (transform k d hnorm)^[n] hard) atTop (𝓝 P) ∧
      score k d = phi k d P ∧ IsLeast (Set.range (phi k d)) (min 0 (score k d)) := by
  sorry

/-- The variational threshold is the unique zero of the branch score in
the interval of densities [(2k-1) log k - 2, (2k-1) log k]. -/
theorem variational_zero {k : ℕ} (hk : 10000 ≤ k) (hl : 128 ≤ log k) :
    threshold k ∈ Ioo (left k) (right k) ∧ score k (threshold k) = 0 ∧
      ∀ x ∈ Icc (left k) (right k), score k x = 0 → x = threshold k := by
  sorry

/-- For each sufficiently large fixed palette, both strict sides hold in
both graph laws. For each sufficiently large fixed density the chromatic
number concentrates on the indicated one value between thresholds or on
the indicated pair at a threshold. -/
theorem er_threshold_location :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop, fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k, location d k) := by
  sorry

end Palomar.ER
