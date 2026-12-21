module

public import Response.Zigzag.Monotone
@[expose] public section
open Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag
variable {u b : ℕ → ℕ} {a : ℝ}

theorem Peak.count_anti (h : Peak u b a) (ha : a ≤ 3/2)
    (X : ∀ i, Graph (u i) → ℝ) (z t : ℕ → ℝ)
    (ht : ∀ᶠ i in atTop, 0 ≤ t i)
    (hl : Tendsto (fun i => (t i + 1)^2/expected (u i) (b i)) atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop, ∀ G (j : Label (u i) (b i)), X i G ≤ X i (plant G j))
    (hu : ∀ᶠ i in atTop, ∀ G (j : Label (u i) (b i)), j ∉ seen G (b i) →
      X i G + 1 ≤ X i (plant G j)) :
    Tendsto (fun i => fraction (hits (X i) univ (z i) (t i))) atTop (𝓝 0) := by
  let q i := (u i).choose (b i)
  have he : OrderAt u (fun i => (q i:ℝ)/(u i).choose (b i)) 0 := by
    apply (OrderAt.fixed h.large zero_lt_one).cong
    filter_upwards [h.lt] with i hi
    exact (div_self (by exact_mod_cast (Nat.choose_pos hi.le).ne' : (q i:ℝ) ≠ 0)).symm
  let A i := many (u i) (b i) (half (q i))
  have hf : Tendsto (fun i => fraction (A i)) atTop (𝓝 0) :=
    h.unseen (half_order h.large he (Eventually.of_forall fun _ => le_rfl))
  have hb : Tendsto (fun i => fraction (hits (X i) (A i)ᶜ (z i) (t i))) atTop (𝓝 0) := by
    have hh := hl.const_mul 8
    simp only [mul_zero,← mul_div_assoc] at hh
    have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun i => sq_nonneg (fraction (hits (X i) (A i)ᶜ (z i) (t i))))
      (by
        filter_upwards [ht,h.lt,hm,hu,h.sharp_pairs ha] with i hr hn hs hk hy
        exact mono_interval (X i) hr hn.le hs hk hy)
    have hx := hv.sqrt
    simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hx
    exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).le) hx
  have hx := hb.add hf
  rw [zero_add] at hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards with i
  apply union_bound
  intro G hG
  by_cases hn : G ∈ A i
  · exact mem_union.mpr (.inr hn)
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_compl.mpr hn,(mem_filter.mp hG).2⟩))
end Response.Zigzag
