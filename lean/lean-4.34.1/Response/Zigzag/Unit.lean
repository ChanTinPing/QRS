module

public import Response.Zigzag.Bill
public import Response.Zigzag.Finite
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag

def fraction {n : ℕ} (B : Finset (Graph n)) := (B.card:ℝ)/Fintype.card (Graph n)

theorem rescale {N m a b r D : ℝ} (hN : 0 < N) (_hm : 0 < m) (hr : 0 < r)
    (h : (a*r)^2 ≤ (b*N)^2 * (m^2 * D)) :
    (a/N)^2 ≤ (b / (r/m))^2 * D := by
  rw [div_div_eq_mul_div]
  field_simp
  linarith

variable {n b : ℕ}

theorem matching_scaled {w : Finset (Label n b) → ℝ} (h : Packing (cand n b) w)
    (A : Finset (Graph n)) (m : ℕ) {r z t : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t)
    (hn : b ≤ n) (hm' : 0 < m)
    (hpair : (∑ i : Label n b, ∑ j, overlap i j) ≤ (n.choose b:ℝ)^2 * normalized n b)
    (hm : ∀ G ∈ A, ∀ T ⊆ seen G b, w T ≠ 0 →
      m + count b G ≤ (n-(used T).card).choose b)
    (hw : ∀ G ∈ A, ∀ T ⊆ seen G b, w T ≠ 0 → ∀ i : Label n b, i ∉ seen G b →
      Disjoint i.val (used T) → r * w T ≤ w (insert i T)) :
    fraction (hits (readout w) A z t) ^ 2 ≤
      ((t+1) / (m * r / 2 / n.choose b))^2 * normalized n b := by
  have hp : 0 < n.choose b := Nat.choose_pos hn
  apply rescale (by positivity) (by positivity) (by positivity)
  exact (matching_interval h A m hr.le hr' ht hm hw).trans
    (mul_le_mul_of_nonneg_left hpair (sq_nonneg _))
end Response.Zigzag
