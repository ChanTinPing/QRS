module

public import TrueFourCycleDensityRecenter
@[expose] public section

/-! The recentering path term is signed: the backtracks must be
subtracted before controlling it. These identities work for the
centered real matrix, which is not itself triangle-free. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def signedRows (B : V → V → ℝ) (a : V) : ℝ := ∑ b,B a b

omit [Fintype V] in
theorem weighted_path_delete_coincidences (B : V → V → ℝ) (h0 : ∀ a, B a a = 0)
    (a b c d : V) :
    (if distinctCycle a b c d then markPath B a b c d else 0) =
      markPath B a b c d -
        (if a=c then markPath B a b c d else 0) -
        (if b=d then markPath B a b c d else 0) -
        (if a=d then markPath B a b c d else 0) +
        (if a=c ∧ b=d then markPath B a b c d else 0) := by
  by_cases hab : a=b
  · subst b
    simp [markPath,h0]
  by_cases hbc : b=c
  · subst c
    simp [markPath,h0]
  by_cases hcd : c=d
  · subst d
    simp [markPath,h0]
  by_cases had : a=d
  · have hac : a ≠ c := fun h => hcd (h.symm.trans had)
    have hbd : b ≠ d := fun h => hab (had.trans h.symm)
    have hdc : d ≠ c := Ne.symm hcd
    simp [distinctCycle,had,hac,hbd,hdc]
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp [distinctCycle,hab,hbc,hcd,had,hac,hbd]

omit [DecidableEq V] in
theorem all_weighted_three_walks (B : V → V → ℝ)
    (hSym : ∀ a b,B a b=B b a) :
    (∑ a,∑ b,∑ c,∑ d,markPath B a b c d) =
      ∑ b,∑ c,signedRows B b*B b c*signedRows B c := by
  unfold markPath signedRows
  have h (a b c : V) : (∑ d,B a b*B b c*B c d) = B a b*B b c*(∑ d,B c d) :=
    (Finset.mul_sum ..).symm
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [←Finset.sum_mul,←Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl (fun a _ => hSym a b)

theorem backtrack_weighted_three_walks_left (B : V → V → ℝ)
    (hSym : ∀ a b,B a b=B b a) :
    (∑ a,∑ b,∑ c,∑ d, if a=c then markPath B a b c d else 0) =
      ∑ a,signedRows B a*(∑ b,B a b^2) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hh (b : V) :
      (∑ c,∑ d, if a=c then markPath B a b c d else 0)
        = ∑ d,markPath B a b a d := by
    rw [Finset.sum_comm]
    simp
  simp_rw [hh,markPath,hSym _ a,←pow_two]
  unfold signedRows
  simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  rw [mul_comm]

theorem backtrack_weighted_three_walks_right (B : V → V → ℝ)
    (hSym : ∀ a b,B a b=B b a) :
    (∑ a,∑ b,∑ c,∑ d, if b=d then markPath B a b c d else 0) =
      ∑ b,signedRows B b*(∑ c,B b c^2) := by
  unfold markPath signedRows
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he (a c : V) : B a b*B b c*B c b = B b a*(B b c)^2 := by
    rw [hSym a b,hSym c b]
    ring
  simp_rw [he,←Finset.mul_sum,←Finset.sum_mul]

theorem signed_shift_path_exact (B : V → V → ℝ) (h0 : ∀ a, B a a = 0)
    (hSym : ∀ a b,B a b=B b a) :
    2*signedShiftPath B =
      (∑ b,∑ c,signedRows B b*B b c*signedRows B c) -
      2*(∑ a,signedRows B a*(∑ b,B a b^2)) +
      (∑ a,∑ b,B a b^3) -
      (∑ a,∑ b,∑ c,B a b*B b c*B c a) := by
  have hClosed :
      (∑ a,∑ b,∑ c,∑ d, if a=d then markPath B a b c d else 0) =
        ∑ a,∑ b,∑ c,B a b*B b c*B c a := by
    simp [markPath]
  have hBoth :
      (∑ a,∑ b,∑ c,∑ d, if a=c ∧ b=d then markPath B a b c d else 0) =
        ∑ a,∑ b,B a b^3 := by
    simp_rw [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    unfold markPath
    rw [hSym b a]
    ring
  unfold signedShiftPath cycleFold
  simp_rw [weighted_path_delete_coincidences B h0]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [all_weighted_three_walks B hSym,backtrack_weighted_three_walks_left B hSym,
    backtrack_weighted_three_walks_right B hSym,hClosed,hBoth]
  ring

end
end JSP960.TrueFourCycle

