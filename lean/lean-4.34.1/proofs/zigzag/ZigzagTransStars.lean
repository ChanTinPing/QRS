module

public import ZigzagTransDenominator
@[expose] public section

/-! The star layer can be handled with a single exchange of sums.
It suffices to keep classes whose intersections with every other
retained class have size at most one. This eliminates the exceptional
same-centre term entirely. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

variable {J S : Finset (Label n b)} {t : EdgeField n} {r : ℝ}

theorem pair_pay (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    {s l : Label n b} (small : (req E s ∩ req E l).card ≤ 2) :
    cubePairMass (ER.pairs n) (odds t) (req E) s l ≤ 4*singlePay E s*singlePay E l := by
  let A := req E s
  let C := req E l
  have sub : A ∪ C ⊆ ER.pairs n :=
    union_subset (sdiff_subset.trans (inside_subset _)) (sdiff_subset.trans (inside_subset _))
  unfold cubePairMass
  rw [oddsProbability_congr (ER.pairs n) (odds t) (P := fun D => req E s ⊆ D ∧ req E l ⊆ D)
    (Q := fun D => A ∪ C ⊆ D) (fun _ _ => union_subset_iff.symm)]
  refine (monomial nn lim sub).2.trans ?_
  rw [singlePay,singlePay,← mul_div_assoc (4:ℝ),mul_one,div_mul_div_comm,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h := card_union_add_card_inter A C
  change A.card + C.card ≤ 2 + (A ∪ C).card
  change (A ∩ C).card ≤ 2 at small
  omega

def affected (S : Finset (Label n b)) (E : ER.Edges n) (l : Label n b) :=
  S.filter (fun s => s ≠ l ∧ ¬Disjoint (req E l) (req E s))

theorem exchange (S J : Finset (Label n b)) (E : ER.Edges n) (t : EdgeField n) :
    ∑ s ∈ S, damage (ER.pairs n) (odds t) (req E) J s =
    ∑ l ∈ J, ∑ s ∈ affected S E l, cubePairMass (ER.pairs n) (odds t) (req E) s l := by
  have m (s : Label n b) : damage (ER.pairs n) (odds t) (req E) J s =
      ∑ l ∈ J, if s ≠ l ∧ ¬Disjoint (req E l) (req E s)
        then cubePairMass (ER.pairs n) (odds t) (req E) s l else 0 := by
    rw [← sum_filter]
    unfold damage
    exact sum_congr (by ext; rw [mem_links,mem_filter]) (fun _ _ => rfl)
  simp only [m,affected,sum_filter]
  exact sum_comm

structure Screened (S J : Finset (Label n b)) (E : ER.Edges n) (c D : ℕ) : Prop where
  size : ∀ s ∈ S, (req E s).card = c
  degree : ∀ l ∈ J, (affected S E l).card ≤ D
  overlap : ∀ l ∈ J, ∀ s ∈ affected S E l, (req E s ∩ req E l).card ≤ 2

theorem stars_saving (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) {c D : ℕ}
    (h : Screened S J E c D) :
    (S.card:ℝ)*((1-c*r)/(2:ℝ)^c) - D*(4/(2:ℝ)^c)*(∑ l ∈ J, singlePay E l) ≤
      saving (ER.pairs n) (odds t) (req E) J S := by
  rw [saving,sum_sub_distrib,exchange,mul_sum]
  apply sub_le_sub
  · rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun s hs => ?_
    rw [← h.size s hs]
    exact (monomial nn lim (show req E s ⊆ ER.pairs n from sdiff_subset.trans (inside_subset _))).1
  apply sum_le_sum
  intro l hl
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.degree l hl))
    (mul_nonneg (by positivity) (pay_pos E l).le))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun s hs => (pair_pay nn lim (h.overlap l hl s hs)).trans_eq ?_
  rw [singlePay,h.size _ (mem_filter.mp hs).1,← mul_div_assoc,mul_one]
#print axioms stars_saving

end Response.Zigzag.Replica.FibreRepair.Transition
end
