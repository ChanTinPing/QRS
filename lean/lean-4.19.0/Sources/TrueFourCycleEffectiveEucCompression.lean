module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def effectiveEucZeroFill (p : I→Prop) [DecidablePred p]
    (x : EuclideanSpace ℝ (Subtype p)) : EuclideanSpace ℝ I :=
  (EuclideanSpace.equiv I ℝ).symm (fun i=>if hi:p i then x ⟨i,hi⟩ else 0)

def effectiveEucRestrict (p : I→Prop) (x : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ (Subtype p) :=
  (EuclideanSpace.equiv (Subtype p) ℝ).symm (fun i=>x i)

omit [Fintype I] in
@[simp] theorem effectiveEucZeroFill_apply (p : I→Prop) [DecidablePred p]
    (x : EuclideanSpace ℝ (Subtype p)) (i : I) :
    effectiveEucZeroFill p x i=if h:p i then x ⟨i,h⟩ else 0 := rfl

omit [Fintype I] in
@[simp] theorem effectiveEucRestrict_apply (p : I→Prop) (x : EuclideanSpace ℝ I)
    (i : Subtype p) : effectiveEucRestrict p x i=x i := rfl

theorem effective_euc_zero_fill_norm (p : I→Prop) [DecidablePred p]
    (x : EuclideanSpace ℝ (Subtype p)) : ‖effectiveEucZeroFill p x‖=‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  rw [←Fintype.sum_subtype_add_sum_subtype p]
  have hZ (i : {i // ¬p i}) : effectiveEucZeroFill p x i=0 := by
    rw [effectiveEucZeroFill_apply,dite_eq_right i.property]
  rw [show (∑ i : {i // ¬p i}, ‖effectiveEucZeroFill p x i‖^2)=0 by apply sum_eq_zero; intro j _; rw [hZ j]; norm_num]
  simp [effectiveEucZeroFill_apply,Subtype.property]

theorem effective_euc_restrict_norm (p : I→Prop) [DecidablePred p]
    (x : EuclideanSpace ℝ I) : ‖effectiveEucRestrict p x‖≤‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [←Fintype.sum_subtype_add_sum_subtype p]
  simpa only [effectiveEucRestrict_apply,le_add_iff_nonneg_right] using
    (sum_nonneg fun i : {i // ¬p i} => fun _=>sq_nonneg ‖x i‖)

theorem effective_euc_compression_operator_bound (p : I→Prop) [DecidablePred p]
    (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ (Subtype p)) :
    ‖effectiveEucRestrict p (T (effectiveEucZeroFill p x))‖≤‖T‖*‖x‖ := by
  refine (effective_euc_restrict_norm p _).trans ((T.le_opNorm _).trans_eq ?_)
  rw [effective_euc_zero_fill_norm]

theorem effective_euc_compressed_coordinates (p : I→Prop) [DecidablePred p]
    (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)
    (A : Matrix I I ℝ) (hA : ∀ y i,T y i=∑ j,A i j*y j)
    (x : EuclideanSpace ℝ (Subtype p)) (i : Subtype p) :
    effectiveEucRestrict p (T (effectiveEucZeroFill p x)) i=∑ j : Subtype p,A i j*x j := by
  rw [effectiveEucRestrict_apply,hA,←Fintype.sum_subtype_add_sum_subtype p]
  have hZ (j : {j // ¬p j}) : effectiveEucZeroFill p x j=0 := by
    rw [effectiveEucZeroFill_apply,dite_eq_right j.property]
  rw [show (∑ j : {j // ¬p j}, A i j*effectiveEucZeroFill p x j)=0 by apply sum_eq_zero; intro j _; rw [hZ j,mul_zero]]
  simp [effectiveEucZeroFill_apply,Subtype.property]

#print axioms effective_euc_compression_operator_bound
#print axioms effective_euc_compressed_coordinates
end
end JSP960.TrueFourCycle
