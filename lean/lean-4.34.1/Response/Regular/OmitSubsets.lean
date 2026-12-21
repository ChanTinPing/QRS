module

public import Response.Regular.Missing
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [DecidableEq C]

theorem omit_subsets (S B : Finset C) (f : Finset C → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (nf : ∀ I, 0 ≤ f I) (m : ∀ I J, I ⊆ J → f J ≤ f I) :
    (∑ I ∈ S.powerset, A^I.card*f I) ≤
      (1+A)^B.card * ∑ I ∈ (S \ B).powerset, A^I.card*f I := by
  let g := fun I : Finset C => (I \ B,I ∩ B)
  let F := fun x : Finset C × Finset C => A^x.2.card * (A^x.1.card * f x.1)
  have inj : Set.InjOn g S.powerset := by
    intro I _ J _ h
    have e := congrArg (fun x : Finset C × Finset C => x.1 ∪ x.2) h
    simpa only [g,Finset.sdiff_union_inter] using e
  have sub : S.powerset.image g ⊆ (S \ B).powerset ×ˢ B.powerset := by
    intro x h
    obtain ⟨I,i,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp i) (Finset.Subset.refl B)),
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  have e (I : Finset C) : A^I.card * f I ≤ F (g I) := by
    refine (mul_le_mul_of_nonneg_left (m (I \ B) I Finset.sdiff_subset) (pow_nonneg ha I.card)).trans_eq ?_
    unfold F g
    dsimp only
    rw [← mul_assoc,← pow_add,Nat.add_comm,Finset.card_sdiff_add_card_inter]
  calc
    _ ≤ ∑ I ∈ S.powerset, F (g I) := Finset.sum_le_sum fun I _ => e I
    _ = ∑ x ∈ S.powerset.image g, F x := (Finset.sum_image inj).symm
    _ ≤ ∑ x ∈ (S \ B).powerset ×ˢ B.powerset, F x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => ?_
      exact mul_nonneg (pow_nonneg ha _) (mul_nonneg (pow_nonneg ha _) (nf _))
    _ = _ := by
      rw [Finset.sum_product,Finset.sum_comm]
      simp only [F,← Finset.mul_sum,← Finset.sum_mul,subset_poly]

end Response.Regular
