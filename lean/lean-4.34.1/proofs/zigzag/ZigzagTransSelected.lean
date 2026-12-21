module

public import ZigzagTransSigns
@[expose] public section

/-! Retaining only feasible permutations in a completion bound. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq I] [DecidableEq J]

def cellSelection (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (Ω : Finset (Equiv.Perm V)) (A : Finset (CellWitness I J X)) :=
  Ω.filter (fun σ => A ⊆ activeCells V row column σ)

theorem selected_weight (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (A : Finset (CellWitness I J X)) (Ω : Finset (Equiv.Perm V))
    (dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices)
    (F : Equiv.Perm V → ℝ) (Fn : ∀ σ, 0 ≤ F σ) {r K : ℝ} (rn : 0 ≤ r) (Kn : 0 ≤ K)
    (bounds : ∀ τ : Equiv.Perm V,
      r * (∑ σ ∈ (cellSelection V row column Ω A).filter (fixedSlots V (A.biUnion cellVertices) τ), F σ) ≤
        K*((V.card-cellOccupancy A).factorial:ℝ)) :
    r * (∑ σ ∈ cellSelection V row column Ω A, F σ) ≤
      K*(∏ c ∈ A, cellSlotNumerator column c)*((V.card-cellOccupancy A).factorial:ℝ) := by
  let G := cellSelection V row column Ω A
  let f := fun σ => if σ ∈ G then r * F σ else 0
  have nn (σ : Equiv.Perm V) : 0 ≤ f σ := by
    unfold f; split
    · exact mul_nonneg rn (Fn σ)
    exact le_rfl
  have h (τ : Equiv.Perm V) :
      (∑ σ ∈ univ.filter (fixedSlots V (A.biUnion cellVertices) τ), f σ) ≤
        K*((V.card-cellOccupancy A).factorial:ℝ) := by
    refine le_trans (le_of_eq ?_) (bounds τ)
    unfold f
    rw [← sum_filter,mul_sum]
    apply sum_congr _ (fun _ _ => rfl)
    ext σ
    simp only [mem_filter,mem_univ,true_and,G,and_comm]
  refine le_trans ?_ (cellFit_weight V column A dis f nn Kn h)
  have sub : G ⊆ univ.filter (cellFit V column A) :=
    fun _ hs => mem_filter.mpr ⟨mem_univ _,cellFit_of_active (mem_filter.mp hs).2⟩
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nn _))
  exact sum_congr rfl fun _ hs => (ite_eq_left hs).symm

#print axioms selected_weight

end Response.Zigzag.Replica.FibreRepair.Transition
end
