module

public import Response.QRS.Foundation
public import Response.QRS.MomentClosure
public import Response.QRS.MomentTwoCopy
@[expose] public section

namespace Response.QRS
open Finset Function
open scoped NNReal

variable {J ι κ : Type} {A : J→Type} [Fintype J] [∀ j,Fintype (A j)]

def MomentWT.ofColumns (K : ι→Mass κ) : MomentWT ι κ where
  coef o i := K i o
  nonneg o i := (K i o).coe_nonneg

open scoped Classical in
/-- Freeze every other input mass at its specified value. Positivity and
the one-slot merge identity identify the resulting response with its
one-hot columns. This is the exact connection between finite moments
and the foundational weighted table, not a second QRS axiom. -/
theorem MomentWT.frozen_columns (K : Table A κ) (x : ∀ j,Mass (A j)) (j : J)
    (p : Posterior (A j)) (o : κ) :
    (ofColumns (fun a=>evalTable K (update x j (unit a)))).out p.val o =
      (evalTable K (update x j (fun a=>⟨p.val a,p.property.1 a⟩)) o : ℝ) := by
  let f (u : Mass (A j)) := evalTable K (update x j u)
  let M := multilinearOf (evalTable K) (table_merge K)
  let v : Mass (A j) := fun a=>⟨p.val a,p.property.1 a⟩
  let L : Mass (A j) →ₗ[ℝ≥0] Mass κ := M.toLinearMap x j
  have hE : f v=∑ a : A j,v a • f (unit a) := by
    change L v=∑ a : A j,v a • L (unit a)
    calc
      L v=L (∑ a : A j,v a • unit a) := congrArg L (basis_expansion v)
      _ = _ := by simp only [map_sum,map_smul]
  have hf := congrArg (fun F : Mass κ=>(F o:ℝ)) hE
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,NNReal.coe_sum,NNReal.coe_mul] at hf
  unfold MomentWT.out MomentWT.ofColumns form
  change (∑ a,(f (unit a) o:ℝ)*p.val a)=(f v o:ℝ)
  rw [hf]
  exact Finset.sum_congr rfl fun a _=>mul_comm _ _

end Response.QRS
