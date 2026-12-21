module

public import ZigzagMenuLoss
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Residue
variable {u A : ℕ → ℕ} {δ v : ℝ}

theorem collision_rare (h : Peak u A δ) (hd : δ ≤ 1/2) (hv : 0 < v) :
    rare (u:=u) fun i => univ.filter (fun G => (u i:ℝ)^v < loss (A i) G) := by
  have hc := (((h.small.mul (h.small.add h.small h.large)).div (OrderAt.base h.large)).mul
    h.amount).add (Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)) h.large
  have hz := ((h.amount.mul hc).div ((OrderAt.base h.large).power v)).zero h.large (by
    rw [max_self,sub_neg,← lt_sub_iff_add_lt']
    refine max_lt (by linarith) (max_lt (by push_cast;linarith) ?_)
    rw [zero_mul]
    linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  have h2 := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul h.small).smaller
    (OrderAt.base h.large) h.large (by norm_num)
  filter_upwards [Cover.starts h,Cover.falling h,h.large.eventually (eventually_gt_atTop 0),h2]
    with i hg he hn ha
  have hb : A i+A i ≤ u i := by
    have hv' : 2*A i ≤ u i := by exact_mod_cast ha.le
    omega
  let T := univ.filter (fun G : Graph (u i) => (u i:ℝ)^v < loss (A i) G)
  have ht : (T.card:ℝ) * (u i:ℝ)^v ≤ ∑ G : Graph (u i), loss (A i) G := by
    rw [← nsmul_eq_mul,← sum_const]
    exact le_trans (sum_le_sum fun G hG => (mem_filter.mp hG).2.le)
      (sum_le_sum_of_subset_of_nonneg (f:=loss (A i)) (subset_univ T) fun _ _ _ => Nat.cast_nonneg _)
  rw [fraction,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (Fintype.card (Graph (u i)):ℝ)]
  exact ht.trans (loss_total hg he hn hb)

#print axioms collision_rare
end Response.Zigzag.Replica.MenuAnchor
