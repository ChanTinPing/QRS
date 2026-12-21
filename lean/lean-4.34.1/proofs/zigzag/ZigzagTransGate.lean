module

public import ZigzagTransSelected
@[expose] public section

/-! A completion bound with a charge for repeated columns and a
different activity in the expanded sum. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 750000 in
theorem selected_assignment (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (rdis : Pairwise fun i j => Disjoint (row i) (row j))
    (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (w u d : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c) (un : ∀ c, 0 ≤ u c) (dn : ∀ c, 0 ≤ d c)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X))
    (sub : ∀ σ ∈ Ω, activeCells V row column σ ⊆ C)
    (F : Equiv.Perm V → ℝ) (Fn : ∀ σ, 0 ≤ F σ) {K M : ℝ} (Kn : 0 ≤ K) (Mn : 0 ≤ M)
    (den : ∀ σ ∈ Ω, ∀ A ⊆ activeCells V row column σ,
      ((V.card-cellOccupancy A).factorial:ℝ)/(V.card.factorial:ℝ) ≤ K*(∏ c ∈ A, d c))
    (completion : ∀ σ ∈ Ω, ∀ A ⊆ activeCells V row column σ, ∀ τ,
      (∏ c ∈ A, w c) * (∑ σ' ∈ (cellSelection V row column Ω A).filter
        (fixedSlots V (A.biUnion cellVertices) τ), F σ') ≤
        (M*(2:ℝ)^repetitions cellColumn A*(∏ c ∈ A, u c))*((V.card-cellOccupancy A).factorial:ℝ)) :
    cellWeightedAverage V row column w Ω F ≤ K*M*exp
      ((∑ c ∈ C, u c*cellSlotNumerator column c*d c) +
        ∑ j, (byColumn cellColumn C (fun c => u c*cellSlotNumerator column c*d c) j)^2/2) := by
  let G := cellSelection V row column Ω
  have cp : 0 < (V.card.factorial:ℝ) := by positivity
  have expn (σ : Equiv.Perm V) (hs : σ ∈ Ω) : cellWeight V row column w σ =
      ∑ A ∈ C.powerset, if A ⊆ activeCells V row column σ then ∏ c ∈ A, w c else 0 := by
    rw [← sum_filter]
    have e : C.powerset.filter (fun A => A ⊆ activeCells V row column σ) =
        (activeCells V row column σ).powerset := by
      ext A
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (sub σ hs),h⟩⟩
    rw [e]
    unfold cellWeight
    simp_rw [add_comm (1:ℝ)]
    rw [prod_add]
    simp only [prod_const_one,mul_one]
  have exact_avg : cellWeightedAverage V row column w Ω F =
      ∑ A ∈ C.powerset, (∏ c ∈ A, w c)*(∑ σ ∈ G A, F σ)/(V.card.factorial:ℝ) := by
    unfold cellWeightedAverage
    rw [sum_congr rfl (fun σ hs => congrArg (F σ*·) (expn σ hs))]
    simp_rw [mul_sum,mul_ite,mul_zero]
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_filter]
    change (∑ σ ∈ G A, F σ*(∏ c ∈ A, w c))/(V.card.factorial:ℝ) =
      (∑ σ ∈ G A, (∏ c ∈ A, w c)*F σ)/(V.card.factorial:ℝ)
    simp_rw [mul_comm (F _) (∏ c ∈ A, w c)]
  rw [exact_avg]
  have bnn (c : CellWitness I J X) : 0 ≤ cellSlotNumerator column c := by unfold cellSlotNumerator; positivity
  have bound (A : Finset (CellWitness I J X)) :
      (∏ c ∈ A, w c)*(∑ σ ∈ G A, F σ)/(V.card.factorial:ℝ) ≤
        K*M*((2:ℝ)^repetitions cellColumn A * ∏ c ∈ A, u c*cellSlotNumerator column c*d c) := by
    by_cases h : (G A).Nonempty
    · obtain ⟨σ,hs⟩ := h
      obtain ⟨ho,subA⟩ := mem_filter.mp hs
      have dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices :=
        fun p hp q hq neq => activeCells_pairwiseDisjoint V row column rdis cdis σ (subA hp) (subA hq) neq
      have mn : 0 ≤ M*(2:ℝ)^repetitions cellColumn A*(∏ c ∈ A, u c) :=
        mul_nonneg (mul_nonneg Mn (by positivity)) (prod_nonneg fun _ _ => un _)
      have Cb := selected_weight V row column A Ω dis F Fn (prod_nonneg fun _ _ => wn _)
        mn (completion σ ho A subA)
      refine (div_le_div_of_nonneg_right Cb cp.le).trans ?_
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (den σ ho A subA)
        (mul_nonneg mn (prod_nonneg fun c _ => bnn c))).trans_eq ?_
      simp_rw [prod_mul_distrib]
      ring
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,mul_zero,zero_div]
      exact mul_nonneg (mul_nonneg Kn Mn) (mul_nonneg (by positivity)
        (prod_nonneg fun c _ => mul_nonneg (mul_nonneg (un c) (bnn c)) (dn c)))
  refine (sum_le_sum fun A _ => bound A).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg Kn Mn)
  exact signed_expansion cellColumn C _ (fun c => mul_nonneg
    (mul_nonneg (un c) (bnn c)) (dn c))

#print axioms selected_assignment

end Response.Zigzag.Replica.FibreRepair.Transition
end
