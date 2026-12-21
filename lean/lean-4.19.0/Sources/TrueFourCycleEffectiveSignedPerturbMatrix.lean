module

public import TrueFourCycleEffectiveSignedVolterraColumn
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

theorem effective_relative_matrix_both_error (W A : Matrix I I ℝ) {ε K : ℝ}
    (hε : 0≤ε)
    (hA : ∀ i j,0≤A i j)
    (hRow : ∀ i,rowAbs A i≤K) (hCol : ∀ j,columnAbs A j≤K)
    (hDiff : ∀ i j,|W i j-A i j|≤ε*A i j) :
    (∀ i,rowAbs (W-A) i≤ε*K) ∧ (∀ j,columnAbs (W-A) j≤ε*K) := by
  constructor
  · intro i
    unfold rowAbs
    calc
      _ ≤ ∑ j,ε*A i j := Finset.sum_le_sum (fun j _=>hDiff i j)
      _ = ε*(∑ j,A i j) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have H := hRow i
        simpa only [rowAbs,fun j => abs_of_nonneg (hA i j)] using H) hε
  · intro j
    unfold columnAbs
    calc
      _ ≤ ∑ i,ε*A i j := Finset.sum_le_sum (fun i _=>hDiff i j)
      _ = ε*(∑ i,A i j) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have H := hCol j
        simpa only [columnAbs,fun i => abs_of_nonneg (hA i j)] using H) hε

theorem effective_singleton_weight_both_error (A u v : Matrix I I ℝ) {ε K : ℝ}
    (hε : 0≤ε) (hε₁ : ε≤1)
    (hA : ∀ i j,0≤A i j)
    (hRow : ∀ i,rowAbs A i≤K) (hCol : ∀ j,columnAbs A j≤K)
    (hu : ∀ i j,|u i j-1|≤ε) (hv : ∀ i j,|v i j-1|≤ε) :
    let W : Matrix I I ℝ := fun i j=>A i j*u i j*v i j
    (∀ i,rowAbs (W-A) i≤3*ε*K) ∧ (∀ j,columnAbs (W-A) j≤3*ε*K) := by
  intro W
  apply effective_relative_matrix_both_error W A (by positivity) hA hRow hCol
  intro i j
  change |A i j*u i j*v i j-A i j|≤_
  rw [show A i j*u i j*v i j-A i j = A i j*(u i j*v i j-1) by ring,
    abs_mul,abs_of_nonneg (hA i j),mul_comm (3*ε) (A i j)]
  apply mul_le_mul_of_nonneg_left _ (hA i j)
  rw [show u i j*v i j-1 = (u i j-1)+(v i j-1)+(u i j-1)*(v i j-1) by ring]
  refine (abs_add_le _ _).trans (((add_le_add (abs_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add (hu i j) (hv i j)) ?_)).trans_eq (by ring))
  rw [abs_mul]
  exact (mul_le_mul (hu i j) (hv i j) (abs_nonneg _) hε).trans
    ((mul_le_mul_of_nonneg_left hε₁ hε).trans_eq (mul_one _))

#print axioms effective_singleton_weight_both_error
end
end JSP960.TrueFourCycle
