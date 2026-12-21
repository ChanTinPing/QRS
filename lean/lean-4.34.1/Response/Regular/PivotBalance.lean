module

public import Response.Regular.PivotSpread
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FreeModule.PID
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot

variable {X A J : Type} [Fintype X] [DecidableEq A] {n : ℕ}
    (ports : X → Fin (n+1) → A × A) (edge : J → A × A)

def column : Option J → X → ℤ
  | none => fun _ => 1
  | some i => portDiff ports Prod.swap (edge i)

def balance : (X → ℤ) →ₗ[ℤ] (Option J → ℤ) := (Matrix.of (column ports edge)).mulVecLin

theorem on_atom (x : X) (i : Option J) :
    balance ports edge (Pi.single x 1) i = column ports edge i x := by
  simp [balance,Matrix.mulVec_single,Matrix.col]

variable {ports edge} {z : A} {ok : A → A → Prop}

theorem atom_basis (stock : Stock ports z ok)
    (left : ∀ a, ok z a) (right : ∀ a, ok a z)
    (live : ∀ i, ok (edge i).1 (edge i).2)
    (inj : Function.Injective edge) (sep : ∀ i j, edge i ≠ (edge j).swap)
    (i : Option J) :
    ∃ t, balance ports edge t = Pi.single i 1 := by
  cases i with
  | none =>
    obtain ⟨x,h⟩ := blank stock (left z)
    refine ⟨Pi.single x 1,?_⟩
    funext j
    rw [on_atom]
    cases j <;> simp [column,h]
  | some i =>
    obtain ⟨x,y,u,v,h⟩ := basis_change stock left right _ _ (live i)
    refine ⟨Pi.single x 1 - Pi.single y 1 - Pi.single u 1 + Pi.single v 1,?_⟩
    funext j
    simp only [map_add,map_sub,Pi.add_apply,Pi.sub_apply,on_atom]
    cases j with
    | none => simp [column]
    | some j =>
      simp only [column,h,Prod.mk.eta,sign,sep,↓reduceIte,sub_zero,Pi.single_apply,
        Option.some.injEq,inj.eq_iff,eq_comm (a:=j)]

theorem full [Fintype J] (stock : Stock ports z ok)
    (left : ∀ a, ok z a) (right : ∀ a, ok a z)
    (live : ∀ i, ok (edge i).1 (edge i).2)
    (inj : Function.Injective edge) (sep : ∀ i j, edge i ≠ (edge j).swap) :
    Function.Surjective (balance ports edge) := by
  choose t h using atom_basis stock left right live inj sep
  intro l
  refine ⟨∑ i, l i • t i,?_⟩
  rw [map_sum]
  funext j
  simp only [map_smul,h,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]

end Response.Regular.Pivot
