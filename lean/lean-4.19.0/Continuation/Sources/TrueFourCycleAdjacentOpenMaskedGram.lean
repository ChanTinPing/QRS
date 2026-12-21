module

-- Source-only: keep signed aggregation, then remove exactly the occupied fourth labels.
public import TrueFourCycleOpenWedgeGramContraction
public import TrueFourCycleAdjacentOccupiedFourthRow
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators Classical
noncomputable section

theorem adjacent_signed_masked_fourth_contraction
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (B : V→V→ℝ) (hDiag : ∀ x,B x x=0)
    (v a c : I→V) (hvA : ∀ i,v i≠a i) (hvC : ∀ i,v i≠c i) (haC : ∀ i,a i≠c i)
    (K : I→ℝ) (outer : I→Prop) (occ : I→V→Prop) (ρ τ η : ℝ)
    (hZero : ∀ i,outer i → K i=0)
    (hGram : ∀ i,|(∑ d,B (c i) d*B d (a i))|≤ρ)
    (hAnchor : ∀ i,|B (c i) (v i)*B (v i) (a i)|≤τ)
    (hOcc : ∀ i,(∑ d,if occ i d then |B (c i) d*B d (a i)| else 0)≤η) :
    |∑ i,K i*(∑ d∈((Finset.univ.erase (v i)).erase (a i)).erase (c i),
      if ¬outer i ∧ ¬occ i d then B (c i) d*B d (a i) else 0)|≤
      (ρ+τ+η)*(∑ i,|K i|) := by
  classical
  let S (i : I) := ((Finset.univ.erase (v i)).erase (a i)).erase (c i)
  let X (i : I) (d : V) := B (c i) d*B d (a i)
  let F (i : I) := ∑ d∈S i,if occ i d then X i d else 0
  have hEq (i : I) : K i*(∑ d∈S i,if ¬outer i ∧ ¬occ i d then X i d else 0) =
      K i*(openWedgeDistinctFourth B (v i) (a i) (c i)-F i) := by
    by_cases h : outer i
    · rw [hZero i h,zero_mul,zero_mul]
    · apply congrArg (fun x=>K i*x)
      unfold openWedgeDistinctFourth F
      change (∑ d∈S i,if ¬outer i ∧ ¬occ i d then X i d else 0) =
        (∑ d∈S i,X i d)-(∑ d∈S i,if occ i d then X i d else 0)
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : occ i d <;> simp [h,hd]
  have hAbs (i : I) : |F i|≤η := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hW (d : V) : |if occ i d then X i d else 0|=
        if occ i d then |X i d| else 0 := by
      by_cases hd : occ i d <;> simp [hd]
    simp_rw [hW]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (S i))
      (fun d _ _=>by split <;> positivity)).trans (hOcc i)
  have hFee : |∑ i,K i*F i|≤η*(∑ i,|K i|) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _=>?_ )
    rw [abs_mul,mul_comm η]
    exact mul_le_mul_of_nonneg_left (hAbs i) (abs_nonneg _)
  change |∑ i,K i*(∑ d∈S i,if ¬outer i ∧ ¬occ i d then X i d else 0)|≤_
  simp_rw [hEq,mul_sub]
  rw [Finset.sum_sub_distrib]
  exact (abs_sub _ _).trans ((add_le_add
    (open_wedge_grouped_signed_gram_bound B hDiag v a c hvA hvC haC K ρ τ hGram hAnchor) hFee).trans_eq (by ring))

#print axioms adjacent_signed_masked_fourth_contraction
end
end JSP960.TrueFourCycle
