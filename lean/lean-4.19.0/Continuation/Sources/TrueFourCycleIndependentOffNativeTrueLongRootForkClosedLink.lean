module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRoster
public import Mathlib.Data.Matrix.Basic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- At a true root fork the arm starts are the SAME other root
vertex s. The final physical seam is an ordinary live link edge,
so adjoining it produces a CLOSED link walk of length a+b+1.
This identity is for the unrestricted finite roster; any extra
repeat or illegal parent read is paid before applying it. -/
theorem off_native_true_root_fork_closed_link
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (hSym : P.transpose=P) (h : ℝ) (s : I) (a b : ℕ) :
    (∑ x : I,∑ y : I,(P^a) s x*(h*P x y)*(P^b) s y) =
      h*(P^(a+b+1)) s s := by
  have hB : (P^b).transpose=P^b := by rw [Matrix.transpose_pow,hSym]
  have hRead (y : I) : (P^b) s y=(P^b) y s := congrFun (congrFun hB y) s
  calc
    _ = h*∑ x : I,∑ y : I,(P^a) s x*(P x y*(P^b) y s) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [hRead]
      ring
    _ = h*(P^a*(P*P^b)) s s := by
      congr 1
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro x _
      rw [Matrix.mul_apply,mul_sum]
    _ = _ := by
      rw [←pow_succ' P b,←pow_add]
      congr 2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
