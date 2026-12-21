module

public import Response.Regular.Missing
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [DecidableEq C] {y : ℝ}

/-- Deleting a distinguished member embeds marked subsets into all subsets.
The bound does not require a positive lower bound on the fugacity. -/
theorem hit_subset (S : Finset C) (i : C) (hy : 0 ≤ y) :
    (∑ I ∈ S.powerset, if i ∈ I then y^I.card else 0) ≤ y*(1+y)^S.card := by
  let F := S.powerset.filter fun I => i ∈ I
  have h (I) (hi : I ∈ F) : i ∈ I := (Finset.mem_filter.mp hi).2
  have sub : F.image (fun I => I.erase i) ⊆ S.powerset := by
    intro J hJ
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hJ
    exact Finset.mem_powerset.mpr ((Finset.erase_subset i I).trans
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1))
  have inj : Set.InjOn (fun I : Finset C => I.erase i) F := by
    intro I hi J hj e
    exact (Finset.insert_erase (h I hi)).symm.trans
      ((congrArg (insert i) e).trans (Finset.insert_erase (h J hj)))
  rw [← Finset.sum_filter,← subset_poly,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun J _ _ => mul_nonneg hy (pow_nonneg hy _)))
  rw [Finset.sum_image inj]
  exact le_of_eq (Finset.sum_congr rfl fun I hi => by
    rw [← pow_succ',Finset.card_erase_add_one (h I hi)])

theorem weighted_incidences (S : Finset C) (hy : 0 ≤ y) (f : C → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ I ∈ S.powerset, y^I.card * ∑ i ∈ I, f i) ≤
      y*(1+y)^S.card * ∑ i ∈ S, f i := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ I ∈ S.powerset, ∑ i ∈ S, (if i ∈ I then y^I.card else 0)*f i := by
      refine Finset.sum_congr rfl fun I hi => ?_
      have e := Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hi)
      simp only [ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,e,Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hit_subset S i hy) (hf i)

end Response.Regular
