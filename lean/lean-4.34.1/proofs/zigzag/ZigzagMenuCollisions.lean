module

public import ZigzagShadowDiscard
public import ZigzagMenuPositive
@[expose] public section

/-! At and below the exchange, deleting both ends of every collision
costs only a subpower number of labels, even on crossing sequences. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Residue
variable {n a : ℕ}

def contacts (s : Label n a) :=
  univ.filter fun t : Label n a => t ≠ s ∧ ¬Disjoint t.val s.val

def clean (G : Graph n) (a : ℕ) :=
  (seen G a).filter fun s => ∀ t ∈ contacts s, t ∉ seen G a

theorem apart_clean (G : Graph n) (a : ℕ) : apart (clean G a) := by
  intro s hs t ht hne
  by_contra hx
  exact (mem_filter.mp ht).2 s (mem_filter.mpr ⟨mem_univ _,hne,hx⟩) (mem_filter.mp hs).1

def contactCost (n a : ℕ) :=
  (a:ℝ)*((a:ℝ)+a)/n * expected n a + Cover.subtotal n a 2 0

theorem contact_bound (g : Cover.Good n a) (he : expected n (a+1) ≤ expected n a)
    (hn : 0 < n) (ha : a+a ≤ n) (s : Label n a) :
    ∑ t ∈ contacts s, Hazard.plain s t ≤ contactCost n a := by
  have hc : (contacts s).card ≤ n.choose a - (n-a).choose a := by
    have hh := Indexed.count_hits (b:=a) ∅ s.val
    rw [card_empty,Nat.sub_zero,(mem_powersetCard.mp s.property).2] at hh
    refine le_trans (card_le_card ?_) hh
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by simp⟩,(mem_filter.mp ht).2.2⟩
  have hm := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans (Indexed.rate_base n a a ha hn)
  let D := (2:ℝ)^(a.choose 2)
  have hp : 0 < D := by unfold D;positivity
  have hh (t : Label n a) (ht : t ∈ contacts s) :
      Hazard.plain s t ≤ 1/D + (if t ∈ Hazard.near s then Hazard.plain s t else 0) := by
    split
    · exact le_add_of_nonneg_left (by positivity)
    rename_i h
    have hl : (s.val ∩ t.val).card < 2 := by
      by_contra! hu
      exact h (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.1,hu⟩)
    simp [Hazard.plain,Nat.choose_eq_zero_of_lt hl,D]
  refine le_trans (sum_le_sum hh) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,contactCost]
  apply add_le_add
  · rw [expected,← mul_div_assoc,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hm hp.le
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (Hazard.plain_sum g he s)
  · exact fun _ ht => (mem_filter.mp ht).2
  intro t _ _
  unfold Hazard.plain
  positivity

#print axioms apart_clean
#print axioms contact_bound
end Response.Zigzag.Replica.MenuAnchor
