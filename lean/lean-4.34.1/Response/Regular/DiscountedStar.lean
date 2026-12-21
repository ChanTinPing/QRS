module

public import Response.Regular.PinActivity
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p t z : ℝ}

def slotDiscount (k d : ℕ) (t : ℝ) :=
  1 + ((d+1:ℕ):ℝ)*(4*(4/(k:ℝ) + 4*(160*softCut k/t)))

theorem discount_pos {k d : ℕ} (hk : 1 ≤ (k:ℝ)) (ht : 0 < t) :
    1 ≤ slotDiscount k d t := by
  have n : 0 ≤ softCut k := div_nonneg (by positivity) (sub_nonneg.mpr hk)
  unfold slotDiscount
  exact le_add_of_nonneg_right (by positivity)

theorem base_line_cap (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (ph : ∀ i : Option C, portMass p i ≤ 2/(Fintype.card C:ℝ))
    (cap : ∀ a b : Labels C, tensor (q p (Fintype.card C)) p a b ≤ 2)
    (a : Labels C) (i : C) :
    (∑ j, letterBase p a (some i,j)) ≤ 4/(Fintype.card C:ℝ) ∧
    (∑ j, letterBase p a (j,some i)) ≤ 4/(Fintype.card C:ℝ) := by
  have h : p < 1 := by linarith
  have g : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have e (l : Option C → Labels C) (u : ∑ j, pairPort p (l j) = portMass p (some i)) :
      (∑ j, letterBase p a (l j)) ≤ 4/(Fintype.card C:ℝ) := by
    have n (b : Labels C) : 0 ≤ pairPort p b :=
      (mul_pos (port_pos hp h small b.1) (port_pos hp h small b.2)).le
    refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (cap a (l j))
      (n (l j))) ?_
    rw [← Finset.mul_sum,u]
    exact (mul_le_mul_of_nonneg_left (ph (some i)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  exact ⟨e (fun j => (some i,j)) (by simp [pairPort,← Finset.mul_sum,port_unit g.ne']),
    e (fun j => (j,some i)) (by simp [pairPort,← Finset.sum_mul,port_unit g.ne'])⟩

theorem discounted_star {d : ℕ} (hp : 0 < p) (hl : p ≤ 1/2) (small : Fintype.card C*p < 1)
    (ph : ∀ i : Option C, portMass p i ≤ 2/(Fintype.card C:ℝ))
    (cap : ∀ a b : Labels C, tensor (q p (Fintype.card C)) p a b ≤ 2)
    (hk : 1 ≤ (Fintype.card C:ℝ)) (ht : 0 < t) (lo : 0 ≤ z) (hi : z ≤ 1)
    (T : Labels C → Labels C → ℝ) (nt : ∀ a b, 0 ≤ T a b)
    (test : TestCaps T (tensor (q p (Fintype.card C)) p) (pairPort p)
      (160*softCut (Fintype.card C)/t)) (a : Labels C) :
    let M := slotDiscount (Fintype.card C) d t
    pinCost p d T a z ≤ ∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2, setCost p d T a z M I J := by
  intro M
  apply star_set_cost p T a z (discount_pos hk ht)
  intro I u J v
  have x := pin_activity nt hp hl small lo hi a (base_line_cap hp hl small ph cap a) test u v
  unfold slotDiscount
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (d+1)),
    Nat.cast_nonneg (α:=ℝ) (I.card+J.card)]

end Response.Regular
