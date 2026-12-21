module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalGram
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalColumns
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Schur's bound in the finite Euclidean space with an honest simple-row support. -/
theorem degree_gate_euclidean_symmetric_roster_norm {I : Type*} [Fintype I]
    (A : EuclideanSpace ℝ I→L[ℝ] EuclideanSpace ℝ I) (S : I→Finset I) (h K : ℝ)
    (hh : 0<h) (hK : 0≤K) (hCount : ∀ i,((S i).card:ℝ)≤K)
    (hSym : ∀ i j,j∈S i ↔ i∈S j)
    (hA : ∀ u i,(A u) i=(∑ j∈S i,u j)/h) : ‖A‖≤K/h := by
  apply A.opNorm_le_bound (div_nonneg hK hh.le)
  intro u
  have hSq : ‖A u‖^2≤(K/h*‖u‖)^2 := by
    rw [degree_gate_euclidean_norm_sq,mul_pow,degree_gate_euclidean_norm_sq]
    simp_rw [hA,div_pow]
    rw [←sum_div,mul_comm (K^2/h^2),←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    have hRows : ∀ i,(∑ j∈S i,u j)^2≤K*(∑ j∈S i,(u j)^2) := by
      intro i
      have H := sum_mul_sq_le_sq_mul_sq (S i) (fun _=>(1:ℝ)) (fun j=>u j)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at H
      exact H.trans (mul_le_mul_of_nonneg_right (hCount i) (sum_nonneg fun _ _=>sq_nonneg _))
    have hSum : (∑ i,∑ j∈S i,(u j)^2)≤K*(∑ j,(u j)^2) := by
      have hRe (i : I) : (∑ j∈S i,(u j)^2)=∑ j,if j∈S i then (u j)^2 else 0 := by
        rw [←sum_filter]; congr 1; ext; simp
      simp_rw [hRe]
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro j _
      simp_rw [hSym _ j]
      rw [←sum_filter,show (univ.filter (fun i=>i∈S j))=S j by ext; simp,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hCount j) (sq_nonneg _)
    calc
      _≤∑ i,K*(∑ j∈S i,(u j)^2) := sum_le_sum fun i _=>hRows i
      _≤_ := by rw [←mul_sum]; exact (mul_le_mul_of_nonneg_left hSum hK).trans_eq (by ring)
  exact le_of_pow_le_pow_left₀ (n:=2) (by decide)
    (mul_nonneg (div_nonneg hK hh.le) (norm_nonneg u)) hSq

end
end JSP960.BookPrivateCavity
