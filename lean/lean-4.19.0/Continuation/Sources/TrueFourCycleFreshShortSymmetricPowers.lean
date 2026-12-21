module

public import TrueFourCycleFreshShortColumn
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators Matrix
noncomputable section

variable {I : Type*} [Fintype I]

def offFreshShortPairing (u v : I → ℝ) : ℝ := ∑ i, u i * v i

theorem off_fresh_short_matrix_pairing (A : Matrix I I ℝ)
    (hSym : ∀ i j, A i j = A j i) (u v : I → ℝ) :
    offFreshShortPairing (A *ᵥ u) v = offFreshShortPairing u (A *ᵥ v) := by
  unfold offFreshShortPairing
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hSym j i]
  ring

theorem off_fresh_short_pairing_iterate (f : (I → ℝ) → I → ℝ)
    (hf : ∀ u v, offFreshShortPairing (f u) v = offFreshShortPairing u (f v))
    (k : ℕ) (u v : I → ℝ) :
    offFreshShortPairing (f^[k] u) v = offFreshShortPairing u (f^[k] v) := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', hf, ih, ← Function.iterate_succ_apply]

/-- Coefficients of the actual infinity transition agree with its
finite matrix, on all input vectors, not merely the standard basis. -/
theorem off_fresh_short_clm_as_matrix [DecidableEq I]
    (A : (I → ℝ) →L[ℝ] (I → ℝ)) (v : I → ℝ) :
    A v = (fun i j => A (Pi.single j 1) i : Matrix I I ℝ) *ᵥ v := by
  have hv : (∑ a, v a • (Pi.single a 1 : I → ℝ)) = v := by
    ext a
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  ext i
  conv_lhs => rw [← hv]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]

end
end JSP960.TrueFourCycle
