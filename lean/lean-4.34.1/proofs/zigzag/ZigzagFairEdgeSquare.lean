module

public import ZigzagRetainedIntensity
@[expose] public section

/-! The covariance target is half the sum of squares of the actual
edge intensities. This identity records its overlap and diagonal terms. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

theorem fairEdgeIntensity_square (z : Label n b → ℝ) :
    (∑ e ∈ ER.pairs n, (fairEdgeIntensity z e)^2) =
      ∑ s, ∑ t, ((pairOverlap s t).choose 2:ℝ)*fairTagged z s*fairTagged z t := by
  have local_eq (s : Label n b) :
      (∑ e ∈ inside s.val, fairEdgeIntensity z e) =
        ∑ t, ((pairOverlap s t).choose 2:ℝ)*fairTagged z t := by
    unfold fairEdgeIntensity
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,← inside_inter,sum_const,nsmul_eq_mul,inside_size,pairOverlap]
  simp_rw [pow_two]
  rw [fairEdgeIntensity_sum]
  simp only [inter_eq_left.mpr (inside_subset _),local_eq]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem fairEdgeIntensity_square_diagonal (z : Label n b → ℝ) :
    (∑ e ∈ ER.pairs n, (fairEdgeIntensity z e)^2) =
      (b.choose 2:ℝ)*(∑ s, (fairTagged z s)^2)+
        ∑ s, ∑ t ∈ univ.erase s, ((pairOverlap s t).choose 2:ℝ)*fairTagged z s*fairTagged z t := by
  rw [fairEdgeIntensity_square,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_erase_add _ _ (mem_univ s),add_comm]
  have e : pairOverlap s s = b := by rw [pairOverlap,inter_self,(mem_powersetCard.mp s.property).2]
  rw [e]
  ring

end Response.Zigzag.Replica.FibreRepair
