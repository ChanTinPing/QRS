module

public import ZigzagWeightedCells
@[expose] public section

/-! The weighted placement expansion after fixing a disjoint block
of slots. The catalogue can exclude the cells already extracted. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

def fixedCellAverage (V S : Finset X) (row : I → Finset X) (column : J → Finset X)
    (keep : CellWitness I J X → Prop) (w : CellWitness I J X → ℝ)
    (Ω : Finset (Equiv.Perm V)) (F : Equiv.Perm V → ℝ) : ℝ :=
  (∑ σ ∈ Ω, F σ*∏ c ∈ (activeCells V row column σ).filter keep, (1+w c)) /
    ((V.card-S.card).factorial:ℝ)

set_option maxHeartbeats 750000 in
theorem fixedCellAverage_bound (V S : Finset X) (τ : Equiv.Perm V) (row : I → Finset X) (column : J → Finset X)
    (rdis : Pairwise fun i j => Disjoint (row i) (row j))
    (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (keep : CellWitness I J X → Prop)
    (w d : CellWitness I J X → ℝ) (wn : ∀ c, 0 ≤ w c) (dn : ∀ c, 0 ≤ d c)
    (Ω : Finset (Equiv.Perm V)) (C : Finset (CellWitness I J X))
    (sub : ∀ σ ∈ Ω, (activeCells V row column σ).filter keep ⊆ C)
    (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    (separate : ∀ σ ∈ Ω, ∀ c ∈ (activeCells V row column σ).filter keep, Disjoint S (cellVertices c))
    (F : Equiv.Perm V → ℝ) (Fn : ∀ σ, 0 ≤ F σ) {K M : ℝ} (Kn : 0 ≤ K) (Mn : 0 ≤ M)
    (den : ∀ σ ∈ Ω, ∀ A ⊆ (activeCells V row column σ).filter keep,
      ((V.card-S.card-cellOccupancy A).factorial:ℝ)/((V.card-S.card).factorial:ℝ) ≤ K*(∏ c ∈ A, d c))
    (completion : ∀ σ ∈ Ω, ∀ A ⊆ (activeCells V row column σ).filter keep, ∀ ρ,
      (∑ σ' ∈ univ.filter (fixedSlots V (S ∪ A.biUnion cellVertices) ρ), F σ') ≤
        M*((V.card-S.card-cellOccupancy A).factorial:ℝ)) :
    fixedCellAverage V S row column keep w Ω F ≤ K*M*exp (∑ c ∈ C, w c*cellSlotNumerator column c*d c) := by
  let B (σ : Equiv.Perm V) := (activeCells V row column σ).filter keep
  let G (A : Finset (CellWitness I J X)) := Ω.filter (fun σ => A ⊆ B σ)
  let Z := ((V.card-S.card).factorial:ℝ)
  have cp : 0 < Z := by unfold Z; positivity
  have expn (σ : Equiv.Perm V) (hs : σ ∈ Ω) :
      (∏ c ∈ B σ, (1+w c)) =
        ∑ A ∈ C.powerset, if A ⊆ B σ then ∏ c ∈ A, w c else 0 := by
    rw [← sum_filter]
    have e : C.powerset.filter (fun A => A ⊆ B σ) = (B σ).powerset := by
      ext A
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (sub σ hs),h⟩⟩
    rw [e]
    simp_rw [add_comm (1:ℝ)]
    rw [prod_add]
    simp only [prod_const_one,mul_one]
  have exact_avg : fixedCellAverage V S row column keep w Ω F =
      ∑ A ∈ C.powerset, (∏ c ∈ A, w c)*(∑ σ ∈ G A, F σ)/Z := by
    change (∑ σ ∈ Ω, F σ*(∏ c ∈ B σ, (1+w c)))/Z = _
    rw [sum_congr rfl (fun σ hs => congrArg (F σ*·) (expn σ hs))]
    simp_rw [mul_sum,mul_ite,mul_zero]
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_filter]
    change (∑ σ ∈ G A, F σ*(∏ c ∈ A, w c))/Z =
      (∑ σ ∈ G A, (∏ c ∈ A, w c)*F σ)/Z
    simp_rw [mul_comm (F _) (∏ c ∈ A, w c)]
  rw [exact_avg]
  have bnn (c : CellWitness I J X) : 0 ≤ cellSlotNumerator column c := by unfold cellSlotNumerator; positivity
  have bound (A : Finset (CellWitness I J X)) :
      (∏ c ∈ A, w c)*(∑ σ ∈ G A, F σ)/Z ≤
        K*M*(∏ c ∈ A, w c*cellSlotNumerator column c*d c) := by
    by_cases h : (G A).Nonempty
    · obtain ⟨σ,hs⟩ := h
      obtain ⟨ho,subA⟩ := mem_filter.mp hs
      have subA' : A ⊆ activeCells V row column σ := subA.trans (filter_subset _ _)
      have dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices :=
        fun p hp q hq neq => activeCells_pairwiseDisjoint V row column rdis cdis σ (subA' hp) (subA' hq) neq
      have sep : Disjoint S (A.biUnion cellVertices) := by
        refine disjoint_left.mpr fun x hx hA => ?_
        obtain ⟨c,hc,h⟩ := mem_biUnion.mp hA
        exact disjoint_left.mp (separate σ ho c (subA hc)) hx h
      have fit : G A ⊆ univ.filter (fun ρ => fixedSlots V S τ ρ ∧ cellFit V column A ρ) := by
        intro ρ hρ
        obtain ⟨hΩ,ha⟩ := mem_filter.mp hρ
        exact mem_filter.mpr ⟨mem_univ _,fix ρ hΩ,cellFit_of_active (ha.trans (filter_subset _ _))⟩
      have Cb := (sum_le_sum_of_subset_of_nonneg fit (fun σ _ _ => Fn σ)).trans
        (fixedCellFit_weight V S τ column A dis sep F Fn Mn (completion σ ho A subA))
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Cb cp.le) (prod_nonneg fun c _ => wn c)).trans ?_
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (den σ ho A subA)
        (mul_nonneg Mn (prod_nonneg fun c _ => bnn c))) (prod_nonneg fun c _ => wn c)).trans_eq ?_
      simp_rw [prod_mul_distrib]
      ring
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,mul_zero,zero_div]
      exact mul_nonneg (mul_nonneg Kn Mn) (prod_nonneg fun c _ => mul_nonneg (mul_nonneg (wn c) (bnn c)) (dn c))
  refine (sum_le_sum fun A _ => bound A).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg Kn Mn)
  have expand : (∑ A ∈ C.powerset, ∏ c ∈ A, w c*cellSlotNumerator column c*d c) =
      ∏ c ∈ C, (1+w c*cellSlotNumerator column c*d c) := by
    symm
    simp_rw [add_comm (1:ℝ)]
    rw [prod_add]
    simp only [prod_const_one,mul_one]
  rw [expand,exp_sum]
  exact prod_le_prod₀ (fun c _ => by unfold cellSlotNumerator; positivity [wn c,dn c])
    (fun c _ => by simpa only [add_comm (1:ℝ)] using add_one_le_exp (w c*cellSlotNumerator column c*d c))

end Response.Zigzag.Replica.FibreRepair
