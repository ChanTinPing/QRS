module
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section
/-!
# Finite Query–Response Systems

A mass table sees the joint mass of a hidden answer and its record.
Merging two possible records at one independent slot before or after
the response is the only algebraic axiom.  No regularity assumption is
needed: nonnegativity makes every additive ray monotone.
-/
open scoped NNReal BigOperators Classical
open Finset Function
noncomputable section
namespace Response.QRS

abbrev Mass (A : Type*) := A → ℝ≥0
abbrev Table {J : Type*} (A : J → Type*) (B : Type*) := (∀ j,A j) → Mass B

variable {J : Type*} {A : J→Type*} {B : Type*}

def unit {X : Type*} (a : X) : Mass X := fun x => if x=a then 1 else 0

def MergeLaw [DecidableEq J] (T : ((j : J)→Mass (A j))→Mass B) : Prop :=
  ∀ x j u v, T (update x j (u+v))=T (update x j u)+T (update x j v)

variable [Fintype J] [∀ j,Fintype (A j)] [DecidableEq J]

def evalTable (K : Table A B) (x : (j : J)→Mass (A j)) : Mass B :=
  fun b => ∑ a : (∀ j,A j), (∏ j,x j (a j))*K a b

theorem merge_iff_unique_table
    (T : ((j : J)→Mass (A j))→Mass B) :
    MergeLaw T ↔ ∃! K : Table A B,T=evalTable K := by
  sorry
end Response.QRS
