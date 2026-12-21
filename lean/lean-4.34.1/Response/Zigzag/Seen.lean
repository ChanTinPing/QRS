module

public import Response.Zigzag.Share
public import Response.Zigzag.Rare
@[expose] public section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}
def many (n b m : ℕ) := univ.filter (fun G : Graph n => m ≤ count b G)

theorem many_bound {m : ℕ} (hm : 0 < m) :
    fraction (many n b m) ≤ expected n b / m := by
  have h1 : (many n b m).card * (m:ℝ) ≤ ∑ G : Graph n, (count b G:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (many n b m))
      (fun _ _ _ => Nat.cast_nonneg _))
    exact sum_le_sum fun G hG => Nat.cast_le.mpr (mem_filter.mp hG).2
  rw [mean_count] at h1
  unfold fraction
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (expected n b)]
  exact h1

theorem many_ratio {m : ℕ} (hm : 0 < m) (hn : b ≤ n) (hb : 3 ≤ b) :
    fraction (many n b m) ≤ 1 / (((m:ℝ)/n.choose b) * (2:ℝ)^b) := by
  have h : b ≤ b.choose 2 := by
    rw [Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact Nat.mul_le_mul_left _ (by omega)
  have h' := Nat.choose_pos hn
  apply (many_bound hm).trans
  unfold expected
  field_simp
  exact pow_le_pow_right₀ (by norm_num) h

def half (m : ℕ) := m - m/2
theorem half_order {u b q : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hs : OrderAt u (fun i => (q i:ℝ)/(u i).choose (b i)) 0)
    (hq : ∀ᶠ i in atTop, q i ≤ (u i).choose (b i)) :
    OrderAt u (fun i => (half (q i):ℝ)/(u i).choose (b i)) 0 := by
  have h := hs.div (OrderAt.fixed hu (show (0:ℝ) < 2 by norm_num))
  rw [sub_zero] at h
  apply squeeze_order hu h
  filter_upwards [hs.pos,hq] with i hi hq'
  have hn : 0 < ((u i).choose (b i):ℝ) := by
    by_contra! hx
    have he : ((u i).choose (b i):ℝ) = 0 := le_antisymm hx (Nat.cast_nonneg _)
    simp [he] at hi
  have he : q i ≤ 2 * half (q i) := by unfold half; omega
  have he' : (q i:ℝ) ≤ 2 * half (q i) := by exact_mod_cast he
  constructor
  · field_simp; linarith
  exact (div_le_one hn).mpr (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hq'))
end Response.Zigzag
