module

public import ZigzagPlacementMoment
public import Response.Zigzag.Dirt
@[expose] public section

/-! The sum of the hole-adjusted candidate probabilities in the damage
estimate is bounded by the ordinary first moment, observed labels, and
the dirty-candidate mass. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {n b k : ℕ}

def holeMass (Y : Finset (Label n b)) : ℝ := ∑ t, Hazard.prob Y t

theorem holeMass_le (Y : Finset (Label n b)) :
    holeMass Y ≤ expected n b + (Y.card:ℝ) + Hazard.dirt Y := by
  have per (t : Label n b) : Hazard.prob Y t ≤
      1/(2:ℝ)^(b.choose 2) + (if t ∈ Y then 1 else 0) + Hazard.dirty Y t := by
    by_cases h : t ∈ Y
    · have hp : Hazard.prob Y t ≤ 1 := by
        unfold Hazard.prob
        exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
      simp only [Hazard.dirty, h, true_or, ite_true, add_zero]
      exact hp.trans (le_add_of_nonneg_left (by positivity))
    · by_cases avoid : Disjoint (inside t.val) (Zigzag.holes Y)
      · rw [Hazard.prob, Hazard.free, sdiff_eq_self_of_disjoint avoid, inside_size,
          (mem_powersetCard.mp t.property).2]
        simp [Hazard.dirty, h, avoid]
      · simp only [Hazard.dirty, h, avoid, or_self, ite_false, add_zero]
        exact le_add_of_nonneg_left (by positivity)
  have h := sum_le_sum (s:=univ) (fun t _ => per t)
  rw [sum_add_distrib, sum_add_distrib] at h
  have labelled : (∑ t : Label n b, if t ∈ Y then (1:ℝ) else 0) = Y.card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [labelled, sum_const, nsmul_eq_mul, card_univ, Zigzag.size, mul_one_div] at h
  exact h

theorem holeMass_tail {u c : ℕ → ℕ} {a s : ℝ} (h : Peak u c a)
    (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hs : 0 < s) :
    rare (u:=u) fun i => univ.filter (fun G : Graph (u i) =>
      (u i:ℝ)^(a+s) < holeMass (seen G (c i))) := by
  let w i := (u i:ℝ)^(a+s/2)
  have hw : OrderAt u w (a+s/2) := by
    simpa only [w, mul_one] using (OrderAt.base h.large).power (a+s/2)
  have counts := count_tail h hw (by linarith)
  have dirt := Hazard.dirt_rare h ha ha' (v:=a+s/2) (by linarith)
  have expectedSmall := h.amount.smaller hw h.large (by linarith)
  have absorb := ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 3)).mul hw).smaller
    ((OrderAt.base h.large).power (a+s)) h.large (by linarith)
  refine rare.sub (counts.add dirt) ?_
  filter_upwards [expectedSmall, absorb] with i hE hA G hG
  by_contra outside
  have co : (count (c i) G:ℝ) ≤ w i := by
    apply le_of_not_gt
    exact fun h => outside (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have di : Hazard.dirt (seen G (c i)) ≤ w i := by
    apply le_of_not_gt
    exact fun h => outside (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have up := holeMass_le (seen G (c i))
  have bad := (mem_filter.mp hG).2
  change ((seen G (c i)).card:ℝ) ≤ w i at co
  linarith

def damageEnvelope (Y : Finset (Label n b)) (V : Block n) (P : Finset (Block n)) : ℝ :=
  ∑ t, Hazard.prob Y t *
    ((∑ σ : Equiv.Perm V, (internalCount t.val P σ:ℝ) * (2:ℝ)^internalCount t.val P σ) /
      V.card.factorial)

theorem damageEnvelope_le (Y : Finset (Label n b)) (hp : P ∈ parts V b k)
    (room : b < V.card) {A : ℝ} (small : A ≤ 1/2)
    (hA : ∀ t : Label n b, placementActivity V t.val P ≤ A) :
    damageEnvelope Y V P ≤ 4 * (b.choose 2:ℝ) * A * holeMass Y := by
  unfold damageEnvelope holeMass
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have ht := (mem_powersetCard.mp t.property).2
  have room' : t.val.card < V.card := by rwa [ht]
  have up := placement_moment t.val room' hp ((hA t).trans small)
  rw [ht] at up
  rw [mul_comm (4 * (b.choose 2:ℝ) * A)]
  exact mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_left (hA t) (by positivity)))
    (by unfold Hazard.prob; positivity)

end Response.Zigzag.Replica.FibreRepair
