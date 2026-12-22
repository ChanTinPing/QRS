module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Uniform compression on finite binary trees

A message is a finite experiment on a hidden bit. A binary gate takes
independent inputs. Its joint output masses are normalized by one common
factor across record pairs. At the root we select one record, then draw
several independent posterior samples conditional on that same record.

Given an accuracy parameter and a maximum number of draws, one compression
rule works after every leaf and gate on every valid tree. It preserves the
prior exactly and its total variation error grows at most linearly with the
number of nodes. Only existence is asserted.
-/

@[expose] public section
open scoped NNReal Classical
open Finset
noncomputable section
namespace Response.QRS

/-- Nonnegative masses for each possible answer. -/
abbrev Mass (A : Type*) := A → ℝ≥0

section
variable {J : Type*} {A : J → Type*} {B : Type*} [Fintype B]

/-- Mass of the record before conditioning. -/
def massTotal (x : Mass B) : ℝ≥0 := ∑ b, x b

/-- Conditional distribution when the record mass is positive. -/
def normalizeMass (x : Mass B) : Mass B := fun b => x b / massTotal x

end

namespace PaidPath
variable {A B C X : Type}

/-- Pay for one record, then draw all coordinates from its posterior. -/
def paid [Fintype B] (r : ℕ) (v : Mass B) (u : Fin r → B) : ℝ≥0 :=
  massTotal v * ∏ i, normalizeMass v (u i)

/-- Reweight all output records with a single common normalizer. -/
def selected [Fintype X] [Fintype A] (p : X → Mass A) : X → Mass A :=
  fun i => (massTotal (∑ a, p a))⁻¹ • p i

/-- The gate acts on the product of the two input masses. -/
def combine [Fintype A] [Fintype B] (K : A → B → Mass C) (p : Mass A) (q : Mass B) : Mass C :=
  fun c => ∑ i, ∑ j, p i * q j * K i j c

/-- A message includes its finite record set and all joint masses. -/
structure Msg (A : Type) where
  record : Type
  [finite : Fintype record]
  joint : record → Mass A

attribute [instance] Msg.finite

/-- Nonnegative output weights indexed by the two input answers. -/
abbrev Gate (A : Type) := A → A → Mass A

/-- Marginal mass of each answer after forgetting the record. -/
def Msg.prior (p : Msg A) : Mass A := ∑ i, p.joint i

/-- Unnormalized output on pairs of child records. -/
def Msg.raw [Fintype A] (K : Gate A) (p q : Msg A) : Msg A where
  record := p.record × q.record
  joint a := combine K (p.joint a.1) (q.joint a.2)

/-- Output after selection. -/
def Msg.join [Fintype A] (K : Gate A) (p q : Msg A) : Msg A where
  record := p.record × q.record
  joint := selected (Msg.raw K p q).joint

variable [Fintype A]

/-- A finite tree with messages at the leaves and a gate at every fork. -/
inductive Tree (A : Type) where
  | leaf (p : Msg A)
  | fork (K : Gate A) (left right : Tree A)

namespace Tree

/-- Count both leaves and internal nodes. -/
def size : Tree A → ℕ
  | leaf _ => 1
  | fork _ l t => l.size + t.size + 1

/-- Exact output with all intermediate records kept. -/
def eval : Tree A → Msg A
  | leaf p => p
  | fork K l t => Msg.join K l.eval t.eval

/-- Apply the same compressor after every leaf and every internal gate. -/
def approx (compress : Msg A → Msg A) : Tree A → Msg A
  | leaf p => compress p
  | fork K l t => compress (Msg.join K (l.approx compress) (t.approx compress))

/-- Exact leaves have total mass one. Each exact gate has positive
retained mass, with no uniform lower bound required. -/
def Valid : Tree A → Prop
  | leaf p => massTotal p.prior = 1
  | fork K l t => l.Valid ∧ t.Valid ∧
      0 < massTotal (combine K l.eval.prior t.eval.prior)

end Tree

namespace Dyadic

/-- For all finite trees the record bound holds at every subtree. For
every valid tree the exact and compressed priors coincide. The half-L¹
distance of the two ordered readout laws is at most the number of nodes
times 2⁻ᵈ, simultaneously for one through R+1 draws. -/
theorem tuned_compressor (d R : ℕ) :
    ∃ C : Msg Bool → Msg Bool,
      (∀ t : Tree Bool, Fintype.card (t.approx C).record ≤
        2 * (d+3) * (4 * (R+d+1) + 2) + 1) ∧
      ∀ (t : Tree Bool), t.Valid →
        (t.approx C).prior = t.eval.prior ∧
        ∀ k : ℕ, k ≤ R → (∑ u, |(∑ a, (paid (k+1) (t.eval.joint a) u : ℝ)) -
          ∑ b, (paid (k+1) ((t.approx C).joint b) u : ℝ)|) / 2 ≤
          t.size * (1/2 : ℝ)^d := by
  sorry

end Dyadic
end PaidPath
end Response.QRS
