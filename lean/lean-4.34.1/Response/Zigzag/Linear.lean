module

public import Response.Zigzag.CountAnti
@[expose] public section
open Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

theorem counted (G : Graph n) (i : Label n b) (k : ℕ) :
    count k G ≤ count k (plant G i) := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.mono_left sdiff_subset⟩

theorem planted (G : Graph n) (i : Label n b) (hi : i ∉ seen G b) :
    count b G + 1 ≤ count b (plant G i) := by
  have he := card_le_card (seen_plant G i)
  rw [card_insert_of_notMem hi] at he
  exact he

def linear (b k : ℕ) (r : ℝ) (G : Graph n) := (count b G:ℝ) + r * count k G

theorem Peak.linear_anti {u b : ℕ → ℕ} {p : ℝ} (h : Peak u b p) (hp : p ≤ 3/2)
    (k : ℕ → ℕ) (r z t : ℕ → ℝ)
    (hr : ∀ᶠ i in atTop, 0 ≤ r i) (ht : ∀ᶠ i in atTop, 0 ≤ t i)
    (hl : Tendsto (fun i => (t i + 1)^2/expected (u i) (b i)) atTop (𝓝 0)) :
    Tendsto (fun i => fraction (hits (linear (n := u i) (b i) (k i) (r i)) univ
      (z i) (t i))) atTop (𝓝 0) := by
  apply h.count_anti hp _ z t ht hl
  · filter_upwards [hr] with i hi
    intro G j
    exact add_le_add (Nat.cast_le.mpr (counted G j _))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (counted G j _)) hi)
  filter_upwards [hr] with i hi
  intro G j hj
  unfold linear
  rw [add_right_comm]
  exact add_le_add (by exact_mod_cast planted G j hj)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (counted G j _)) hi)
end Response.Zigzag
#print axioms Response.Zigzag.Peak.linear_anti
