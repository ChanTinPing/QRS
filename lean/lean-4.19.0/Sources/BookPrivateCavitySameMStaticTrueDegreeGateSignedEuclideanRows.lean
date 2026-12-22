module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedConjugation
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOperatorRows
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset NormedSpace
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def degreeGateToEuclidean : (E→ℝ) ≃L[ℝ] EuclideanSpace ℝ E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : E=>ℝ)).symm

theorem degree_gate_euclidean_apply (A : (E→ℝ)→L[ℝ] (E→ℝ)) (u : EuclideanSpace ℝ E) (i : E) :
    (degreeGateConjugate degreeGateToEuclidean A u) i=∑ j,degreeGateOperatorEntry A i j*u j := by
  let L := degreeGateToEuclidean (E:=E)
  obtain ⟨v,rfl⟩ := L.surjective u
  change (degreeGateConjugate L A (L v)) i=_
  rw [degree_gate_conjugate_apply]
  exact degree_gate_operator_as_row A v i

omit [DecidableEq E] in
theorem degree_gate_euclidean_norm_sq (u : EuclideanSpace ℝ E) : ‖u‖^2=∑ i,(u i)^2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : E=>ℝ) u

theorem degree_gate_euclidean_operator_symm (A : (E→ℝ)→L[ℝ] (E→ℝ))
    (hA : ∀ i j,degreeGateOperatorEntry A i j=degreeGateOperatorEntry A j i) :
    ∀ u v : EuclideanSpace ℝ E,
      ⟪u,degreeGateConjugate degreeGateToEuclidean A v⟫=⟪degreeGateConjugate degreeGateToEuclidean A u,v⟫ := by
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial,dotProduct]
  change (∑ i,(degreeGateConjugate degreeGateToEuclidean A v) i*u i)=
    (∑ i,v i*(degreeGateConjugate degreeGateToEuclidean A u) i)
  simp_rw [degree_gate_euclidean_apply,mul_sum,sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA i j]
  ring

theorem degree_gate_euclidean_from_two_abs_rows (A : (E→ℝ)→L[ℝ] (E→ℝ)) (P : ℝ) (hP : 0≤P)
    (hRows : ∀ i,∑ j,|degreeGateOperatorEntry A i j|≤P)
    (hCols : ∀ j,∑ i,|degreeGateOperatorEntry A i j|≤P) :
    ‖degreeGateConjugate degreeGateToEuclidean A‖≤P := by
  let L := degreeGateConjugate degreeGateToEuclidean A
  apply L.opNorm_le_bound hP
  intro u
  have hRow (i : E) : ((L u) i)^2≤P*(∑ j,|degreeGateOperatorEntry A i j| *(u j)^2) := by
    rw [degree_gate_euclidean_apply A]
    exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r:=fun j=>degreeGateOperatorEntry A i j*u j)
      (f:=fun j=>|degreeGateOperatorEntry A i j|) (g:=fun j=>|degreeGateOperatorEntry A i j| *(u j)^2)
      (fun _ _=>abs_nonneg _) (fun _ _=>by positivity)
      (fun j _=>by apply le_of_eq; rw [mul_pow,←sq_abs (degreeGateOperatorEntry A i j)]; ring)).trans
      (mul_le_mul_of_nonneg_right (hRows i) (sum_nonneg fun _ _=>by positivity))
  have hCol (j : E) :
      ∑ i,|degreeGateOperatorEntry A i j| *(u j)^2≤P*(u j)^2 := by
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (hCols j) (sq_nonneg _)
  have hNorm : ‖L u‖^2≤(P*‖u‖)^2 := by
    rw [degree_gate_euclidean_norm_sq,mul_pow,degree_gate_euclidean_norm_sq]
    calc
      _ ≤ ∑ i,P*(∑ j,|degreeGateOperatorEntry A i j| *(u j)^2) := sum_le_sum fun i _=>hRow i
      _ = P*(∑ j,∑ i,|degreeGateOperatorEntry A i j| *(u j)^2) := by rw [←mul_sum,Finset.sum_comm]
      _ ≤ P*(∑ j,P*(u j)^2) := mul_le_mul_of_nonneg_left (sum_le_sum fun j _=>hCol j) hP
      _ = _ := by rw [←mul_sum]; ring
  nlinarith only [hNorm,norm_nonneg (L u),mul_nonneg hP (norm_nonneg u)]

theorem degree_gate_euclidean_from_symmetric_max_rows (A : (E→ℝ)→L[ℝ] (E→ℝ))
    (hSym : ∀ i j,degreeGateOperatorEntry A i j=degreeGateOperatorEntry A j i) :
    ‖degreeGateConjugate degreeGateToEuclidean A‖≤‖A‖ :=
  degree_gate_euclidean_from_two_abs_rows A ‖A‖ (norm_nonneg _) (degree_gate_operator_abs_row A)
    (fun j=>by simpa only [hSym] using degree_gate_operator_abs_row A j)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
