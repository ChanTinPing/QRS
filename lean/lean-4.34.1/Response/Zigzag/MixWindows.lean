module

public import Response.Zigzag.Orders
public import Response.Zigzag.Trade
public import Response.Zigzag.Income
public import Response.Zigzag.Stock
@[expose] public section
open Finset Filter Real
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag.Tilt
variable {u b m : ℕ → ℕ} {p q : ℝ} {k : ℕ → ℝ}

theorem mix_windows (h : Peak u b p) (hp : 1 ≤ p) (hp' : p ≤ 3/2)
    (hm : ∀ᶠ i in atTop, m i ≤ stopAt (u i) (b i))
    (hk : ∀ᶠ i in atTop, narrow (u i) (b i) (k i))
    (t z : ℕ → ℝ) (ht : OrderAt u t q) (hq : q < 1-p/2) :
    Tendsto (fun i => fraction (hits (totalLog (mix (b i) (k i) (m i) (n := u i)))
      univ (z i) (t i))) atTop (𝓝 0) := by
  obtain ⟨l,A,hl,he,hs⟩ := h.stock
  let w i := mix (b i) (k i) (m i) (n := u i)
  have hu : Tendsto (fun i => fraction (hits (totalLog (w i)) (A i) (z i) (t i)))
      atTop (𝓝 0) := by
    apply h.offers hp' ht (max_lt hq (by linarith)) (income_rate h hp hl) w A
    · exact Eventually.of_forall fun _ _ => mix_pack _
    · exact Eventually.of_forall fun _ _ _ _ => mix_grows _ _ _
    filter_upwards [hs,hm,hk,(price_rate h).pos] with i hi hm' hk' hr
    intro G hG T hT
    have hb := hk'.1.size
    exact trade hk' hm' hi.1 (hi.2 G hG) (min_le_left _ _) (min_le_right _ _)
      (le_min hr.le zero_le_one) (income_low (by omega)) income_high hT
  have hx := hu.add he
  rw [zero_add] at hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards with i
  apply union_bound
  intro G hG
  by_cases hn : G ∈ A i
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hn,(mem_filter.mp hG).2⟩))
  exact mem_union.mpr (.inr (mem_compl.mpr hn))
end Response.Zigzag.Tilt
#print axioms Response.Zigzag.Tilt.mix_windows
