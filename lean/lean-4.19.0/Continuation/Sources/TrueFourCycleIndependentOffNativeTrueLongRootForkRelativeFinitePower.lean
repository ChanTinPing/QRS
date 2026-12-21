module

public import TrueFourCycleEffectivePhysicalAnchorFixedWord
public import TrueFourCycleIndependentOffNativeTrueLongRootForkEndpointRepeatFactor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- Noncommutative finite telescope. P and its centered residual E
need not commute, even though both matrices are symmetric. -/
theorem off_long_root_relative_power_tele
    {I : Type*} [Fintype I] [DecidableEq I] (P E : Matrix I I ℝ) (K : ℕ) :
    P^K-E^K=∑ j∈range K,P^(K-1-j)*(P-E)*E^j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hRw :
        (∑ j∈range K,P^(K+1-1-j)*(P-E)*E^j) =
          P*(∑ j∈range K,P^(K-1-j)*(P-E)*E^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show K+1-1-j=(K-1-j)+1 by omega,pow_succ']
      simp only [mul_assoc]
    rw [hRw,←ih,show K+1-1-K=0 by omega,pow_zero,one_mul,pow_succ' P,pow_succ' E]
    simp only [mul_sub,sub_mul]
    abel

/-- Positive postmultiplication propagates the relative entry estimate
from the first mixed length. Only the true row mass error is used. -/
theorem off_long_root_relative_extend
    {I : Type*} [Fintype I] [DecidableEq I] (B C : Matrix I I ℝ)
    (d ε δ : ℝ) (hε : 0≤ε)
    (hB : ∀ i j,0≤B i j)
    (hMass : ∀ i,|(∑ j, B i j)-1|≤δ)
    (hC : ∀ i j,|d*C i j-1|≤ε) (i j : I) :
    |d*(B*C) i j-1|≤ε*(1+δ)+δ := by
  rw [Matrix.mul_apply]
  have hSplit : d*(∑ k,B i k*C k j)-1 =
      (∑ k,B i k*(d*C k j-1))+((∑ k,B i k)-1) := by
    rw [Finset.mul_sum]
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib]
    have h : (∑ k, d*(B i k*C k j))=∑ k,B i k*(d*C k j) :=
      Finset.sum_congr rfl (fun _ _=>by ring)
    rw [h]
    ring
  rw [hSplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hMass i))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k,B i k*ε := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (hB i k)]
      exact mul_le_mul_of_nonneg_left (hC k j) (hB i k)
    _ ≤ _ := by
      rw [←Finset.sum_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (hMass i)).2]) hε

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
