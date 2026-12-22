module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite responses, record changes and selection

The mass of a record and its hidden answer is retained until the last step.
A response accepts nonnegative inputs and is additive in one slot at a time.
We ask when a coarse experiment can replace the original one for every such
response. Testing a single output is enough. Positive total output mass is
required only for the posterior interpretation.

These statements concern §§1–3 of *Query–Response Systems*. Products describe
the chosen experiment. Dependent readings can be one joint slot, but a
product of their separate marginals need not give their joint mass.
-/

@[expose] public section
open scoped NNReal BigOperators
open Finset Function
noncomputable section
namespace Response.QRS

/-- A vector of nonnegative masses, with no normalization requirement. -/
abbrev Mass (A : Type*) := A → ℝ≥0

/-- One output vector for every completed tuple of answers. -/
abbrev Table {J : Type*} (A : J → Type*) (B : Type*) := (∀ j, A j) → Mass B

section Representation
variable {J : Type*} {A : J → Type*} {B : Type*}

/-- Splitting a mass in any one slot splits the output additively. -/
def MergeLaw [DecidableEq J] (T : ((j : J) → Mass (A j)) → Mass B) : Prop :=
  ∀ x j u v, T (update x j (u + v)) = T (update x j u) + T (update x j v)

variable [Fintype J] [∀ j, Fintype (A j)] [DecidableEq J]

/-- Evaluate a table on the product of the input masses. -/
def evalTable (K : Table A B) (x : (j : J) → Mass (A j)) : Mass B :=
  fun b => ∑ a : (∀ j, A j), (∏ j, x j (a j)) * K a b

/-- §1. The merge law alone gives a unique table, even with no slots.
The output alphabet need not be finite here. -/
theorem merge_iff_unique_table (T : ((j : J) → Mass (A j)) → Mass B) :
    MergeLaw T ↔ ∃! K : Table A B, T = evalTable K := by
  sorry

variable [Fintype B]

/-- Total retained mass. -/
def massTotal (x : Mass B) : ℝ≥0 := ∑ b, x b

/-- Normalize a positive branch. A zero branch has zero weight below. -/
def normalizeMass (x : Mass B) : Mass B := fun b => x b / massTotal x

/-- A common strictly positive bound on all column masses. -/
def realizationCap (K : Table A B) : ℝ≥0 :=
  1 + ∑ a : (∀ j, A j), massTotal (K a)

/-- A random output, with an extra outcome for rejection. -/
def realizeColumn (K : Table A B) (a : ∀ j, A j) : Mass (Option B)
  | none => 1 - massTotal (K a) / realizationCap K
  | some b => K a b / realizationCap K

/-- §1. The distribution including rejection has total mass one. -/
theorem realizeColumn_total (K : Table A B) (a : ∀ j, A j) :
    massTotal (realizeColumn K a) = 1 := by
  sorry

/-- §1. Restoring the common factor recovers every output coordinate. -/
theorem realize_weighted (K : Table A B) (x : (j : J) → Mass (A j)) (b : B) :
    realizationCap K * (∑ a : (∀ j, A j), (∏ j, x j (a j)) * realizeColumn K a (some b)) =
      evalTable K x b := by
  sorry

end Representation

/-- One input mass vector for each slot. -/
abbrev Input {ι : Type} (A : ι → Type) := ∀ j, Mass (A j)

section Records
variable {ι : Type} [DecidableEq ι] [Fintype ι] {A : ι → Type} {B : Type}
  {F G : ι → Type} [∀ i, Fintype (F i)] {T : Input A → B → ℝ≥0}

/-- At each slot, the joint masses of records and answers. -/
abbrev Record (F A : ι → Type) := ∀ i, F i → A i → ℝ≥0

/-- Output mass at a specified record tuple. -/
def respond (T : Input A → B → ℝ≥0) (p : Record F A) (a : ∀ i, F i) :=
  T (fun i => p i (a i))

/-- Mix the fine records with a separate nonnegative kernel in each slot. -/
def reduce (p : Record F A) (g : ∀ i, F i → G i → ℝ≥0) : Record G A :=
  fun i b => ∑ a, g i a b • p i a

/-- Product weight for routing a fine tuple to a coarse tuple. -/
def route (g : ∀ i, F i → G i → ℝ≥0) (a : ∀ i, F i) (b : ∀ i, G i) :=
  ∏ i, g i (a i) (b i)

/-- Mass of the completed tuple in the product experiment. -/
def joint (p : Record F A) (x : ∀ i, F i) (a : ∀ i, A i) :=
  ∏ i, p i (x i) (a i)

/-- §2. Testing all scalar merging responses is equivalent to matching
the joint masses for every completed tuple. -/
theorem universal [∀ i, Fintype (A i)] (p : Record F A) (q : Record G A)
    (w : (∀ i, F i) → ℝ≥0) (b : ∀ i, G i) :
    (∀ T : Input A → Unit → ℝ≥0, MergeLaw T →
      respond T q b = ∑ x, w x • respond T p x) ↔
    (∀ a, joint q b a = ∑ x, w x * joint p x a) := by
  sorry

/-- §2. The joint-mass condition suffices for vector responses of any size. -/
theorem MergeLaw.joint_transport [∀ i, Fintype (A i)] (h : MergeLaw T)
    (p : Record F A) (q : Record G A) (w : (∀ i, F i) → ℝ≥0) (b : ∀ i, G i)
    (hw : ∀ a, joint q b a = ∑ x, w x * joint p x a) :
    respond T q b = ∑ x, w x • respond T p x := by
  sorry

/-- §2. Independent record changes commute with every merging response.
Their weights need not sum to one. -/
theorem MergeLaw.transport (h : MergeLaw T) (p : Record F A)
    (g : ∀ i, F i → G i → ℝ≥0) (b : ∀ i, G i) :
    respond T (reduce p g) b =
      ∑ a : ∀ i, F i, route g a b • respond T p a := by
  sorry

end Records

section Conditioning
variable {B X : Type} [Fintype B] [Fintype X]

/-- The selected weight of a fine record, including its surviving mass. -/
def weights (w : X → ℝ≥0) (y : X → B → ℝ≥0) (q : B → ℝ≥0) (x : X) :=
  w x * massTotal (y x) / massTotal q

/-- §3. Given the output mass identity and a positive coarse mass, the
selected weights sum to one and average fine posteriors to the coarse one. -/
theorem calibrated {w : X → ℝ≥0} {y : X → B → ℝ≥0} {q : B → ℝ≥0}
    (h : q = ∑ x, w x • y x) (hq : massTotal q ≠ 0) :
    (∑ x, weights w y q x) = 1 ∧
    ∀ b, (∑ x, weights w y q x * normalizeMass (y x) b) = normalizeMass q b := by
  sorry

end Conditioning
end Response.QRS
