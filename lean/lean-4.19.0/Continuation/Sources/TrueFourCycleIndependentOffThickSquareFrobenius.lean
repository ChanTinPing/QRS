module

public import TrueFourCycleIndependentOffThickActualMatrixEnvelope
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Matrix JSP960.TrueFourCycle
open scoped Classical BigOperators
noncomputable section

theorem off_thick_matrix_square_frobenius
    {I : Type*} [Fintype I] [DecidableEq I] (W : Matrix I I ℝ) (D E : ℝ)
    (hDiag : ∀ i,|(W^2) i i|≤D)
    (hOff : ∀ i j,i≠j→|(W^2) i j|≤E) :
    (∑ u,∑ i,((W^2) i u)^2)≤
      (Fintype.card I:ℝ)*(D^2+(Fintype.card I:ℝ)*E^2) := by
  have hCell (u i : I) :
      ((W^2) i u)^2≤E^2+(if i=u then D^2 else 0) := by
    by_cases h : i=u
    · subst i
      rw [ite_eq_left rfl,←sq_abs ((W^2) u u)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hDiag u) 2).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    · rw [ite_eq_right h,add_zero,←sq_abs ((W^2) i u)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hOff i u h) 2
  calc
    _ ≤ ∑ u,∑ i,(E^2+(if i=u then D^2 else 0)) :=
      Finset.sum_le_sum fun u _=>Finset.sum_le_sum (fun i _=>hCell u i)
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
