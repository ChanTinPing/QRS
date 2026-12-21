module

public import BookPrivateCavitySameMStaticMultiRootCrossBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {R : Type*} [Fintype R]

def excludedPairRoster (bad : R→R→Bool) (i : R) : Finset R :=
  Finset.univ.filter fun j=>bad i j=true

theorem excludedPair_swap_sum (bad : R→R→Bool) (hSym : ∀i j,bad i j=bad j i) (y : R→ℝ) :
    (∑ i,∑ j∈excludedPairRoster bad i,(y j)^2) =
      ∑ i,∑ _j∈excludedPairRoster bad i,(y i)^2 := by
  unfold excludedPairRoster
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by rw [hSym j i]))

/-- Conditioning two uniform roots on disjointness costs only the forbidden degree
times the empirical second moment, without a uniform maximum-score bound. -/
theorem excludedPair_covariance_budget (bad : R→R→Bool) (hSym : ∀i j,bad i j=bad j i)
    (d : ℕ) (hDeg : ∀i,(excludedPairRoster bad i).card≤d) (y : R→ℝ) :
    |∑ i,∑ j∈excludedPairRoster bad i,y i*y j| ≤ d*(∑ i,(y i)^2) := by
  let X := ∑ i,∑ _j∈excludedPairRoster bad i,(y i)^2
  have hX : X≤d*(∑ i,(y i)^2) := by
    unfold X
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _=>?_
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDeg i) (sq_nonneg _)
  calc
    _ ≤ ∑ i,∑ j∈excludedPairRoster bad i,|y i*y j| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i,∑ j∈excludedPairRoster bad i,((y i)^2+(y j)^2)/2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,←sq_abs (y i),←sq_abs (y j)]
      nlinarith [sq_nonneg (|y i|-|y j|)]
    _ = X := by
      simp only [←Finset.sum_div,Finset.sum_add_distrib]
      rw [excludedPair_swap_sum bad hSym y]
      change (X+X)/2=X
      ring
    _ ≤ _ := hX

theorem complementaryPair_centered_sum (bad : R→R→Bool) (y : R→ℝ)
    (hMean : (∑ i,y i)=0) :
    (∑ i,∑ j∈excludedPairRoster (fun i j=>!bad i j) i,y i*y j) =
      -(∑ i,∑ j∈excludedPairRoster bad i,y i*y j) := by
  have hFull : (∑ i,∑ j,y i*y j)=0 := by
    simp_rw [←Finset.mul_sum,hMean,mul_zero,Finset.sum_const_zero]
  have hSplit : (∑ i,∑ j,y i*y j)=
      (∑ i,∑ j∈excludedPairRoster (fun i j=>!bad i j) i,y i*y j)+
      (∑ i,∑ j∈excludedPairRoster bad i,y i*y j) := by
    simp_rw [excludedPairRoster,Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    by_cases hb : bad i j=true
    · simp [hb]
    · have hc : bad i j=false := Bool.eq_false_iff.mpr hb
      simp [hc]
  linarith

end JSP960.BookPrivateCavity.SameM
