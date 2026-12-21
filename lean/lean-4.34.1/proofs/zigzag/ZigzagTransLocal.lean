module

public import ZigzagTransPayment
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c : ℕ} {Z : Finset (Label n (c+1))}


def cost (Z : Finset (Label n (c+1))) (P : Finset (Block n)) :=
  let F := internal P \ Zigzag.holes Z
  rowsCost Z F + activatedDirt Z F + extraCost Z (topFamily P c (Zigzag.holes Z)) F

theorem cost_nn (Z : Finset (Label n (c+1))) (P : Finset (Block n)) : 0 ≤ cost Z P :=
  add_nonneg (add_nonneg (sum_nonneg (fun _ _ => row_nn _ _))
    (sum_nonneg (fun _ _ => dirty_nn _ _))) (extra_nn _ _ _)

theorem one_nn (P : Finset (Block n)) (H : ER.Edges n) (s : Label n b) :
    0 ≤ chargeOne P H s := by unfold chargeOne localFactor; split <;> positivity

theorem two_nn (P : Finset (Block n)) (H : ER.Edges n) (s : Label n b) :
    0 ≤ chargeTwo P H s := by unfold chargeTwo localFactor; split <;> positivity

theorem local_mono (hh : H ⊆ Zigzag.holes Y) (P : Finset (Block n)) (s : Label n b) :
    localFactor P (Zigzag.holes Y) s ≤ localFactor P H s :=
  pow_le_pow_right₀ (by norm_num) (card_le_card (sdiff_subset_sdiff (Subset.refl _) hh))

theorem one_ge {s : Label n b} (hs : s ∈ activeList Y (internal P \ Zigzag.holes Y)) :
    1 ≤ chargeOne P H s := by
  rw [chargeOne,ite_eq_left (triggered hs)]
  exact one_le_pow₀ (by norm_num)

theorem extra_local (hp : P ∈ parts V (c+1) k) (hh : H ⊆ Zigzag.holes Z)
    {s : Label n (c+1)}
    (hs : s ∈ extra Z (topFamily P c (Zigzag.holes Z)) (internal P \ Zigzag.holes Z)) :
    singlePay ((internal P \ Zigzag.holes Z) ∪ Zigzag.holes Z) s ≤
      dirty Z s * chargeOne P H s + fair (c+1)*chargeTwo P H s := by
  rw [local_payment]
  have a := (mem_sdiff.mp hs).1
  by_cases hd : Disjoint (inside s.val) (Zigzag.holes Z)
  · rw [chargeTwo,ite_eq_left (hard hp hs hd), Hazard.prob,Hazard.free,
      sdiff_eq_self_of_disjoint hd,inside_size,(mem_powersetCard.mp s.property).2]
    exact le_add_of_nonneg_of_le (mul_nonneg (dirty_nn _ _) (one_nn _ _ _))
      (mul_le_mul_of_nonneg_left (local_mono hh _ _) (fair_pos _).le)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (fair_pos _).le (two_nn _ _ _))
  have e : dirty Z s = Hazard.prob Z s := by
    rw [dirty,ite_eq_right (not_or.mpr ⟨(mem_sdiff.mp (mem_filter.mp a).1).2,hd⟩)]
  rw [← e,chargeOne,ite_eq_left (triggered a)]
  exact mul_le_mul_of_nonneg_left (local_mono hh _ _) (dirty_nn _ _)

theorem cost_local (hp : P ∈ parts V (c+1) k) (hh : H ⊆ Zigzag.holes Z) :
    cost Z P ≤ ∑ s, (payOne Z s * chargeOne P H s + fair (c+1)*chargeTwo P H s) := by
  let F := internal P \ Zigzag.holes Z
  have row : rowsCost Z F ≤ ∑ s, row Z s * chargeOne P H s := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (row_nn _ _) (one_nn _ _ _)))
    exact fun _ hs => le_mul_of_one_le_right (row_nn _ _) (one_ge (generic_active hs))
  have d : activatedDirt Z F ≤ ∑ s, dirty Z s * chargeOne P H s := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (dirty_nn _ _) (one_nn _ _ _)))
    exact fun _ hs => le_mul_of_one_le_right (dirty_nn _ _) (one_ge hs)
  have e : extraCost Z (topFamily P c (Zigzag.holes Z)) F ≤
      ∑ s, (dirty Z s * chargeOne P H s + fair (c+1)*chargeTwo P H s) := by
    refine (sum_le_sum (fun _ hs => extra_local hp hh hs)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    exact fun _ _ _ => add_nonneg (mul_nonneg (dirty_nn _ _) (one_nn _ _ _))
      (mul_nonneg (fair_pos _).le (two_nn _ _ _))
  refine le_trans (add_le_add (add_le_add row d) e) ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  unfold payOne
  exact le_of_eq (by ring)
#print axioms cost_local

end Response.Zigzag.Replica.FibreRepair.Transition
end
