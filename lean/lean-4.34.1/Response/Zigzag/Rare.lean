module

public import Response.Zigzag.Slow
public import Response.Zigzag.Thin
@[expose] public section
open Filter Real Finset
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag
variable {n b s : ℕ} {G : Graph n}

theorem limited (h : G ∉ accident n b s) (T : Finset (Label n b))
    (hl : T ⊆ seen G b) (ha : apart T) : T.card < s := by
  by_contra! hn
  obtain ⟨U,hu,hh⟩ := exists_subset_card_eq hn
  exact h (mem_filter.mpr ⟨mem_univ _,U,mem_mats.mpr ⟨hh,ha.sub hu⟩,hu.trans hl⟩)

theorem fraction_nonneg (A : Finset (Graph n)) : 0 ≤ fraction A := by
  unfold fraction
  positivity

theorem Peak.rare {u b : ℕ → ℕ} (h : Peak u b) :
    ∃ s : ℕ → ℕ, covers u b s 0 ∧
      Tendsto (fun i => fraction (accident (u i) (b i) (s i))) atTop (𝓝 0) := by
  let act (i : ℕ) (δ : ℝ) := fraction (accident (u i) (b i) ⌊δ * u i / b i⌋₊)
  obtain ⟨δ,hd,hp,he⟩ := slow (fun i d => act i d ≤ d)
    (fun d h' => (h.sparse h').eventually (ge_mem_nhds h'))
  refine ⟨fun i => ⌊δ i * u i / b i⌋₊,?_,?_⟩
  · unfold covers
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    · exact Eventually.of_forall fun i => by positivity
    filter_upwards [h.small.pos,(OrderAt.base h.large).pos] with i hi hi'
    rw [div_le_iff₀ hi',← le_div_iff₀ hi]
    exact Nat.floor_le (by have := hp i; positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun i => fraction_nonneg _) he
end Response.Zigzag
