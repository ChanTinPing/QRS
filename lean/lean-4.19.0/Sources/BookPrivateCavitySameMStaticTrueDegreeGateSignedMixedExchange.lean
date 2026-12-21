module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedResidual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_mixed_resource_sum_exchange {E T : Type*} (A : Finset E) (D : Finset T)
    (R : E→T→ℝ) (h C : ℝ) (hh : 0<h)
    (hC : ∀ e∈A,(∑ t∈D,|R e t|)≤C) :
    ∑ t∈D,|(∑ e∈A,R e t)/h|≤(A.card:ℝ)*C/h := by
  simp_rw [abs_div,abs_of_nonneg hh.le]
  rw [←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hh.le
  calc
    _ ≤ ∑ t∈D,∑ e∈A,|R e t| := sum_le_sum fun _ _=>Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e∈A,∑ t∈D,|R e t| := Finset.sum_comm
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hC

theorem degree_gate_mixed_bounded_divisor {T : Type*} (A : Finset T)
    (x d : T→ℝ) (B P : ℝ) (_hP : 0≤P)
    (hd : ∀ t∈A,1/2≤d t) (hB : ∑ t∈A,|x t|≤B)
    (hx : ∀ t∈A,|x t|≤P) :
    (∑ t∈A,|x t/d t|)≤2*B ∧ (∀ t∈A,|x t/d t|≤2*P) := by
  have h (t : T) (ht : t∈A) : |x t/d t|≤2*|x t| := by
    have hp : 0<d t := by linarith [hd t ht]
    rw [abs_div,abs_of_nonneg hp.le,div_le_iff₀ hp]
    nlinarith [mul_nonneg (abs_nonneg (x t)) (show 0≤2*d t-1 by linarith [hd t ht])]
  refine ⟨(sum_le_sum h).trans ?_,fun t ht=>(h t ht).trans (mul_le_mul_of_nonneg_left (hx t ht) (by norm_num))⟩
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hB (by norm_num)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
