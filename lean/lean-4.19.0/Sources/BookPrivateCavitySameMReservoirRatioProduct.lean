module

public import BookPrivateCavitySameMReservoirProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {K E : Type*} [DecidableEq K] [DecidableEq E]

theorem constraint_ratio_deviation
    (L : Finset E) (B J : Finset K) (C : K→Finset E) (z : E→ℂ) (b : ℝ)
    (hb : 0≤b)
    (hZ : ∀ J'⊆J,partition L (B∪J') C z≠0)
    (hP : ∀ J'⊆J,∀ k∈J,
       ‖pinnedPartition L (B∪J') C (C k) z/partition L (B∪J') C z‖≤b) :
    ‖partition L (B∪J) C z/partition L B C z-1‖≤(1+b)^J.card-1 := by
  induction J using Finset.induction_on with
  | empty =>
      have hz := hZ ∅ (Finset.Subset.refl _)
      simp at hz
      simp [hz]
  | @insert k J hk ih =>
      let Z := partition L B C z
      let Zold := partition L (B∪J) C z
      let Znew := partition L (B∪insert k J) C z
      let P := pinnedPartition L (B∪J) C (C k) z
      have hJ : J⊆insert k J := Finset.subset_insert _ _
      have hZ' := hZ J hJ
      have hZh : Zold≠0 := hZ'
      have hOld := ih (fun S hS => hZ S (hS.trans hJ))
        (fun S hS j hj => hP S (hS.trans hJ) j (hJ hj))
      change ‖Zold/Z-1‖≤(1+b)^J.card-1 at hOld
      have hp : ‖P/Zold‖≤b := hP J hJ k (Finset.mem_insert_self _ _)
      have hNew : Znew=Zold-P := by
        have hId : B∪insert k J=insert k (B∪J) := by
          apply Finset.ext
          intro i
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        unfold Znew Zold P
        rw [hId,eq_sub_iff_add_eq]
        exact (partition_add_constraint L (B∪J) C z k).symm
      have hRat : Znew/Z-1=(1-P/Zold)*(Zold/Z-1)-P/Zold := by
        rw [hNew]
        have hbase : Z≠0 := by simpa [Z] using hZ ∅ (Finset.empty_subset _)
        field_simp [hbase,hZh]
        ring
      change ‖Znew/Z-1‖≤_
      rw [hRat,Finset.card_insert_of_notMem hk,pow_succ]
      have hP' : ‖(1:ℂ)-P/Zold‖≤1+b :=
        (norm_sub_le _ _).trans (by simpa using add_le_add_left hp 1)
      calc
        _ ≤ ‖(1-P/Zold)*(Zold/Z-1)‖+‖P/Zold‖ := norm_sub_le _ _
        _ ≤ (1+b)*((1+b)^J.card-1)+b := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hP' hOld (norm_nonneg _) (by positivity)) hp
        _ = _ := by ring

theorem constraint_ratio_small
    (L : Finset E) (B J : Finset K) (C : K→Finset E) (z : E→ℂ) (b : ℝ)
    (hb : 0≤b) (hsize : (J.card:ℝ)*b≤1/2)
    (hZ : ∀ J'⊆J,partition L (B∪J') C z≠0)
    (hP : ∀ J'⊆J,∀ k∈J,
       ‖pinnedPartition L (B∪J') C (C k) z/partition L (B∪J') C z‖≤b) :
    ‖partition L (B∪J) C z/partition L B C z-1‖≤2*(J.card:ℝ)*b :=
  (constraint_ratio_deviation L B J C z b hb hZ hP).trans (small_product_exp_bound b hb _ hsize)

end JSP960.BookPrivateCavity.SameM.Reservoir
