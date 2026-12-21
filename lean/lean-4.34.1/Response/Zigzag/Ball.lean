module

public import Response.Zigzag.Good
public import Response.Zigzag.Limit
@[expose] public section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag
variable {u b : ℕ → ℕ} {w : ∀ i, Finset (Label (u i) (b i)) → ℝ}

structure Weights (u b : ℕ → ℕ) (w : ∀ i, Finset (Label (u i) (b i)) → ℝ) : Prop where
  valid : ∀ᶠ i in atTop, 0 < w i ∅ ∧ (∀ T, 0 ≤ w i T) ∧ (∀ T, w i T ≠ 0 → apart T)
  next : ∀ s : ℕ → ℕ, covers u b s 0 → ∃ r, OrderAt u r 0 ∧
    ∀ᶠ i in atTop, r i ≤ 1 ∧ ∀ T : Finset (Label (u i) (b i)), T.card < s i → w i T ≠ 0 →
      ∀ j : Label (u i) (b i), j ∉ T → Disjoint j.val (used T) → r i * w i T ≤ w i (insert j T)

theorem Peak.windows (h : Peak u b) (hw : Weights u b w) (t z : ℕ → ℝ)
    {a : ℝ} (ht : OrderAt u t a) (ha : a < 1/2) :
    Tendsto (fun i => fraction (hits (readout (w i)) univ (z i) (t i))) atTop (𝓝 0) := by
  obtain ⟨s,m,A,hs,he,hm,hg⟩ := h.available
  obtain ⟨r,hr,hr'⟩ := hw.next s hs
  have hh : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ 1 ∧ 0 < m i := by
    filter_upwards [hm.pos,hr.pos,hr'] with i hi hi' hj
    refine ⟨hi',hj.1,?_⟩
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hi
  have hd : OrderAt u (fun i => m i * r i / 2 / (u i).choose (b i)) 0 := by
    have H := (hm.mul hr).div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
    rw [add_zero,sub_zero] at H
    apply H.cong
    filter_upwards with i
    ring
  have hp : ∀ᶠ i in atTop, Packing (cand (u i) (b i)) (w i) := by
    filter_upwards [hw.valid] with i hi
    apply packing hi.2.1 hi.1
    exact fun T hT j hj k hk hn => hi.2.2 T hT j hj k hk hn.symm
  have hu : Tendsto (fun i => fraction (hits (readout (w i)) (A i) (z i) (t i)))
      atTop (𝓝 0) := by
    apply h.small_intervals w A m r t z hh hd ht ha hp
    filter_upwards [hw.valid,hr'] with i hi hj
    intro G hG T hT hn
    obtain ⟨hc,hb⟩ := hg i G hG T hT (hi.2.2 T hn)
    exact ⟨hb,fun j he' => hj.2 T hc hn j (fun h' => he' (hT h'))⟩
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
end Response.Zigzag
