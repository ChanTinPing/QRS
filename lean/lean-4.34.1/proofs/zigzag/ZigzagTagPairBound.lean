module

public import Response.Zigzag.OffDiagonal
@[expose] public section

/-! Retained-tag neighbor sums and the part of the pair sum where two
distinct labels meet in at least three vertices. The two-point term is
reserved for the covariance calculation. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def pairOverlap (s t : Label n b) : ℕ := (s.val ∩ t.val).card

def overlapNeighbors (cut : ℕ) (s : Label n b) : Finset (Label n b) :=
  univ.filter (fun t => s ≠ t ∧ cut ≤ pairOverlap s t)

def neighborMass (s t : Label n b) : ℝ :=
  (2:ℝ)^((pairOverlap s t).choose 2)/(2:ℝ)^(b.choose 2)

def pairBudget (n b cut : ℕ) : ℝ :=
  (b:ℝ)*(inner n b+expected n b*(base n b^cut+Sharp.ratio n b^3))

theorem neighborMass_sum_le {cut : ℕ} (s : Label n b)
    (hn : b ≤ n) (hr : Sharp.ratio n b ≤ 1) (ht : Sharp.tail n b ≤ 1) (hh : tip n b ≤ 1)
    (hb : base n b ≤ 1) :
    ∑ t ∈ overlapNeighbors cut s, neighborMass s t ≤ pairBudget n b cut := by
  let D := (2:ℝ)^(b.choose 2)
  let P := inner n b*D+(n.choose b:ℝ)*(base n b^cut+Sharp.ratio n b^3)
  have pos : 0 < D := by unfold D; positivity
  have pnonneg : 0 ≤ P := by unfold P inner tip Sharp.tail Sharp.ratio base; positivity
  have local_bound (j : ℕ) (hj : j < b) (hcutj : cut ≤ j) :
      ((slice s j).card:ℝ) * (2:ℝ)^(j.choose 2) ≤ P := by
    by_cases near : b ≤ 5*j
    · refine le_trans ?_ (le_add_of_nonneg_right ?_)
      · by_cases edge : b ≤ j+5
        · refine (tip_bound s hj.le edge).trans (mul_le_mul_of_nonneg_right ?_ pos.le)
          exact (pow_le_of_le_one (by unfold tip; positivity) hh (by omega : b-j ≠ 0)).trans
            (le_add_of_nonneg_right (by unfold Sharp.tail; positivity))
        · refine (Sharp.near_bound s hj.le near).trans (mul_le_mul_of_nonneg_right ?_ pos.le)
          exact (pow_le_pow_of_le_one (by unfold Sharp.tail; positivity) ht (by omega : 5 ≤ b-j)).trans
            (le_add_of_nonneg_left (by unfold tip; positivity))
      · unfold base Sharp.ratio
        positivity
    · apply le_trans _ (le_add_of_nonneg_left (by unfold inner tip Sharp.tail; positivity))
      by_cases small : j ≤ 3
      · exact (base_bound s hj.le small hn).trans (mul_le_mul_of_nonneg_left
          ((pow_le_pow_of_le_one (by unfold base; positivity) hb hcutj).trans
            (le_add_of_nonneg_right (by unfold Sharp.ratio; positivity))) (by positivity))
      · exact (far_three s (by omega) (by omega) hn hr).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (by unfold base; positivity)) (by positivity))
  have rows : ∀ j ∈ range b, ∑ t ∈ slice s j,
      (if cut ≤ j then (2:ℝ)^(j.choose 2) else 0) ≤ P := by
    intro j hj
    by_cases h : cut ≤ j
    · rw [ite_eq_left h,sum_const,nsmul_eq_mul]
      exact local_bound j (mem_range.mp hj) h
    · simp only [ite_eq_right h,sum_const_zero]
      exact pnonneg
  have sum_rows := sum_le_sum rows
  rw [sum_const,card_range,nsmul_eq_mul] at sum_rows
  unfold neighborMass
  rw [← sum_div]
  apply (div_le_iff₀ pos).mpr
  refine le_trans ?_ (sum_rows.trans_eq ?_)
  · simp only [overlapNeighbors,slice,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro t _
    split_ifs with h
    · have hlt : pairOverlap s t < b := by
        have hs := (mem_powersetCard.mp s.property).2
        have ht := (mem_powersetCard.mp t.property).2
        by_contra! hbig
        apply h.1
        exact Subtype.ext ((eq_of_subset_of_card_le inter_subset_left (hs.le.trans hbig)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (ht.le.trans hbig)))
      have one := single_le_sum (f:=fun j => if (s.val ∩ t.val).card = j then
        (if cut ≤ j then (2:ℝ)^(j.choose 2) else 0) else 0)
        (fun i _ => by split <;> first | split <;> positivity | positivity) (mem_range.mpr hlt)
      have hcut' : cut ≤ (s.val ∩ t.val).card := h.2
      simpa [pairOverlap,hcut'] using one
    · exact sum_nonneg fun _ _ => by split <;> first | split <;> positivity | positivity
  · unfold P pairBudget expected D
    field_simp

theorem pairBudget_order {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a) {cut : ℕ} :
    OrderAt u (fun i => pairBudget (u i) (b i) cut) (max (-1) (a + max (-(cut:ℝ)) (-(12/5:ℝ)))) := by
  have inner_rate := (tip_rate h).add (h.sharp_tail.nat 5) h.large
  have outer_rate := ((base_rate h).nat cut).add (h.sharp_ratio.nat 3) h.large
  have total := h.small.mul (inner_rate.add (h.amount.mul outer_rate) h.large)
  norm_num at total
  simpa only [pairBudget,inner,mul_neg_one,max_self] using total

theorem neighborMass_window {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a) :
    ∀ᶠ i in atTop, ∀ cut, ∀ s : Label (u i) (b i),
      ∑ t ∈ overlapNeighbors cut s, neighborMass s t ≤ pairBudget (u i) (b i) cut := by
  let C := OrderAt.fixed h.large zero_lt_one
  filter_upwards [h.lt,h.sharp_ratio.smaller C h.large (by norm_num),h.sharp_tail.smaller C h.large (by norm_num),
    (tip_rate h).smaller C h.large (by norm_num),(base_rate h).smaller C h.large (by norm_num)]
    with i hi hr ht hh hb cut s
  exact neighborMass_sum_le s hi.le hr.le ht.le hh.le hb.le

end Response.Zigzag.Replica.FibreRepair
