module

public import ZigzagTransScreen
@[expose] public section

/-! Summing the generic and extension costs on the forced side.
The full conditioning list remains intact. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard
variable {c : ℕ} {U : Finset (Block n)} {D : Block n} {x : Fin n}
  {s l : Label n (c+1)}

variable {Z : Finset (Label n (c+1))}

theorem first_pay (Y : Finset (Label n b)) (F : ER.Edges n) :
    ∑ s ∈ firstList Y F, singlePay (F ∪ Zigzag.holes Y) s ≤ 2*(expected n b + dirt Y) := by
  rw [← all_fair,Hazard.dirt,← sum_add_distrib,mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ (firstList Y F))
    (fun l _ _ => mul_nonneg (by norm_num) (add_nonneg (fair_pos _).le (dirty_nn _ _))))
  intro l hl
  exact (shrink (first_loss hl Subset.rfl)).trans
    (mul_le_mul_of_nonneg_left (prob_upper (first_sub hl)) (by norm_num))

def starCredit (Y : Finset (Label n (c+1))) (U : Finset (Block n)) (F : ER.Edges n) (r : ℝ) :=
  let S := stars U (F ∪ Zigzag.holes Y) c
  (S.card:ℝ)*((1-c*r)/(2:ℝ)^c) -
    (((c+1).choose 2 * 4 : ℕ):ℝ)*(4/(2:ℝ)^c)*
      (S.card*(1/(2:ℝ)^c)+2*(expected n (c+1) + dirt Y))

theorem star_charge (h : Pack U F c) {t : EdgeField n} {r : ℝ} (nn : ∀ e, 0 ≤ t e)
    (lim : ∀ e, t e ≤ r) :
    starCredit Z U F r ≤ saving (ER.pairs n) (odds t) (req (F ∪ Zigzag.holes Z))
      (stars U (F ∪ Zigzag.holes Z) c ∪ firstList Z F) (stars U (F ∪ Zigzag.holes Z) c) := by
  let H := F ∪ Zigzag.holes Z
  let S := stars U H c
  have sc : Screened S (S ∪ firstList Z F) H c ((c+1).choose 2 * 4) :=
    star_screen h subset_union_left
  refine le_trans ?_ (stars_saving nn lim sc)
  unfold starCredit
  dsimp only
  refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_union (stars_disjoint h)]
  refine add_le_add ?_ (first_pay _ _)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun s hs => by rw [singlePay,sc.size s hs]

theorem stars_le (h : Pack U F c) {t : EdgeField n} {r : ℝ} (nn : ∀ e, 0 ≤ t e)
    (lim : ∀ e, t e ≤ r) :
    avoid Z F t ≤ reduced Z F F t * exp (-starCredit Z U F r) := by
  let H := F ∪ Zigzag.holes Z
  let S := stars U H c
  have sub : S ∪ firstList Z F ⊆ pending Z := union_subset (is_pending h) first_sub
  have ub := append_upper (B := ER.pairs n) (o := odds t) (s := req H)
    (J := S ∪ firstList Z F) (fun _ => (exp_pos _).le)
    (fun _ => sdiff_subset.trans (inside_subset _)) (stars_disjoint h : Disjoint S (firstList Z F))
    (fun _ => mem_union)
  exact ((surv_anti (o := odds t) (fun _ => (exp_pos _).le) _ _ sub).trans ub).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (star_charge h nn lim)))
      (surv_nn (o := odds t) (fun _ => (exp_pos _).le) _ _ _))

theorem forced_upper (h : Pack U F c) {t : EdgeField n} {r : ℝ} (hr : 0 ≤ r)
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) :
    avoid Z F t ≤ base Z F t * exp (-(savingFloor Z F r 2 + starCredit Z U F r)) := by
  rw [neg_add,exp_add,← mul_assoc]
  exact (stars_le h nn lim).trans (mul_le_mul_of_nonneg_right
    (reduced_bound hr nn lim Subset.rfl (double Z F)) (exp_pos _).le)
#print axioms forced_upper

end Response.Zigzag.Replica.FibreRepair.Transition
end
