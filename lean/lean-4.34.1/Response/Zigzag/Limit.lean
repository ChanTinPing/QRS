module

public import Response.Zigzag.Unit
@[expose] public section
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag

variable {u b : ℕ → ℕ}

theorem Peak.anti {p d t : ℕ → ℝ} {a : ℝ} (h : Peak u b)
    (hd : OrderAt u d 0) (ht : OrderAt u t a) (ha : a < 1/2)
    (hp : ∀ᶠ i in atTop, (p i)^2 ≤ ((t i+1)/d i)^2 * normalized (u i) (b i)) :
    Tendsto p atTop (𝓝 0) := by
  have ht' := ((ht.add (OrderAt.fixed h.large zero_lt_one) h.large).div hd).nat 2
  have hz := (ht'.mul h.rate).zero h.large (by
    push_cast
    rcases le_total a 0 with hl|hl
    · rw [max_eq_right hl]; norm_num
    rw [max_eq_left hl]; linarith)
  have H := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun i => sq_nonneg (p i)) hp
  have hu := H.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hu
  exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).le) hu

theorem Peak.small_intervals (h : Peak u b)
    (w : ∀ i, Finset (Label (u i) (b i)) → ℝ)
    (A : ∀ i, Finset (Graph (u i))) (m : ℕ → ℕ) (r t z : ℕ → ℝ) {a : ℝ}
    (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ 1 ∧ 0 < m i)
    (hd : OrderAt u (fun i => m i * r i / 2 / (u i).choose (b i)) 0)
    (ht : OrderAt u t a) (ha : a < 1/2)
    (hw : ∀ᶠ i in atTop, Packing (cand (u i) (b i)) (w i))
    (hg : ∀ᶠ i in atTop, ∀ G ∈ A i, ∀ T ⊆ seen G (b i), w i T ≠ 0 →
      m i + count (b i) G ≤ (u i-(used T).card).choose (b i) ∧
      ∀ j : Label (u i) (b i), j ∉ seen G (b i) →
        Disjoint j.val (used T) → r i * w i T ≤ w i (insert j T)) :
    Tendsto (fun i => fraction (hits (readout (w i)) (A i) (z i) (t i))) atTop (𝓝 0) := by
  apply h.anti hd ht ha
  filter_upwards [hr,hw,hg,h.lt,h.pair_bound,ht.pos] with i hi hi' hg' hn hp ht'
  apply matching_scaled hi' _ _ hi.1 hi.2.1 ht'.le hn.le hi.2.2 hp
  · exact fun G hG T hT hne => (hg' G hG T hT hne).1
  exact fun G hG T hT hne => (hg' G hG T hT hne).2
end Response.Zigzag
