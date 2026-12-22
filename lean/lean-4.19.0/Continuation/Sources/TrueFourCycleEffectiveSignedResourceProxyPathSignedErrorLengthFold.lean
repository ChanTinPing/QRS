module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section
variable {Q : Type*} [Fintype Q]

/-- Fold only the actual-to-common differences over sampled
length and role, not the signed comparison covariance itself. -/
theorem effective_proxy_signed_error_length_fold (S : Finset ℕ)
    (A B : Fin 2→ℕ→Q→Fin 3→ℝ) (C D : ℕ→Q→Fin 3→ℝ)
    {X Y : ℝ}
    (hAB : ∀ j,∀ L∈S,(∑ q,∑ i,|A j L q i-B j L q i|)≤X)
    (hCD : ∀ L∈S,(∑ q,∑ i,|C L q i-D L q i|)≤Y) :
    ((∑ q,∑ i,|(∑ j : Fin 2,∑ L∈S,A j L q i)-
        (∑ j : Fin 2,∑ L∈S,B j L q i)|)≤2*(S.card:ℝ)*X) ∧
    ((∑ q,∑ i,|(∑ L∈S,C L q i)-(∑ L∈S,D L q i)|)≤(S.card:ℝ)*Y) := by
  classical
  constructor
  · simp_rw [←sum_sub_distrib]
    let W (q : Q) (i : Fin 3) (j : Fin 2) (L : ℕ) := |A j L q i-B j L q i|
    calc
      _ ≤ ∑ q,∑ i,∑ j,∑ L∈S,W q i j L :=
        sum_le_sum fun q _=>sum_le_sum fun i _=>(abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j _=>abs_sum_le_sum_abs _ _)
      _ = ∑ q,∑ j,∑ i,∑ L∈S,W q i j L := sum_congr rfl fun q _=>sum_comm
      _ = ∑ j,∑ q,∑ i,∑ L∈S,W q i j L := sum_comm
      _ = ∑ j,∑ q,∑ L∈S,∑ i,W q i j L :=
        sum_congr rfl fun j _=>sum_congr rfl fun q _=>sum_comm
      _ = ∑ j,∑ L∈S,∑ q,∑ i,W q i j L := sum_congr rfl fun j _=>sum_comm
      _ ≤ ∑ _ : Fin 2,∑ _∈S,X := sum_le_sum fun j _=>sum_le_sum fun L hL=>hAB j L hL
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring
  · simp_rw [←sum_sub_distrib]
    let W (q : Q) (i : Fin 3) (L : ℕ) := |C L q i-D L q i|
    calc
      _ ≤ ∑ q,∑ i,∑ L∈S,W q i L :=
        sum_le_sum fun q _=>sum_le_sum fun i _=>abs_sum_le_sum_abs _ _
      _ = ∑ q,∑ L∈S,∑ i,W q i L := sum_congr rfl fun q _=>sum_comm
      _ = ∑ L∈S,∑ q,∑ i,W q i L := sum_comm
      _ ≤ ∑ _∈S,Y := sum_le_sum fun L hL=>hCD L hL
      _ = _ := by simp only [sum_const,nsmul_eq_mul]

#print axioms effective_proxy_signed_error_length_fold
end
end JSP960.TrueFourCycle
