module

public import Response.Zigzag.Good
public import Response.Zigzag.SharpRate
@[expose] public section
open Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

theorem mono_interval (X : Graph n → ℝ) {t z : ℝ} (ht : 0 ≤ t) (hn : b ≤ n)
    (hm : ∀ G (i : Label n b), X G ≤ X (plant G i))
    (hu : ∀ G (i : Label n b), i ∉ seen G b → X G + 1 ≤ X (plant G i))
    (hp : (∑ s : Label n b, ∑ u, overlap s u) ≤
      (n.choose b:ℝ) * (2 * (2:ℝ)^(b.choose 2))) :
    fraction (hits X (many n b (half (n.choose b)))ᶜ z t) ^ 2 ≤
    8 * (t+1)^2 / expected n b := by
  have hN := Nat.choose_pos hn
  have hg (G) (hG : G ∈ (many n b (half (n.choose b)))ᶜ) :
      (n.choose b:ℝ)/2 ≤ ∑ i : Label n b, min 1 (X (plant G i)-X G) := by
    have hl : (seen G b).card < half (n.choose b) := by
      by_contra! hh
      exact mem_compl.mp hG (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have he : n.choose b ≤ 2*(seen G b)ᶜ.card := by
      rw [card_compl,size]
      unfold half at hl
      omega
    apply le_trans (b := ∑ _ ∈ (seen G b)ᶜ, (1:ℝ))
    · rw [sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ (by norm_num),mul_comm]
      exact_mod_cast he
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (seen G b)ᶜ) (fun i _ _ =>
      le_min zero_le_one (sub_nonneg.mpr (hm G i))))
    apply sum_le_sum
    intro i hi
    exact le_min le_rfl (by linarith [hu G i (mem_compl.mp hi)])
  have ha := (interval (z := z) X _ ht (by positivity) hm hg).trans
    (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  unfold fraction expected
  field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<n.choose b by positivity)
  linarith only [ha]
end Response.Zigzag
