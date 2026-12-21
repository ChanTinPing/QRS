module

public import Response.Zigzag.Seen
@[expose] public section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag
variable {u b q : ℕ → ℕ} {n : ℕ}

theorem Peak.unseen {p : ℝ} (h : Peak u b p)
    (hq : OrderAt u (fun i => (q i:ℝ)/(u i).choose (b i)) 0) :
    Tendsto (fun i => fraction (many (u i) (b i) (q i))) atTop (𝓝 0) := by
  have h1 := ((OrderAt.fixed h.large zero_lt_one).div (hq.mul h.dyadic)).zero h.large
    (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [hq.pos,h.lt,h.big.eventually (eventually_ge_atTop 3)] with i hi hn hb
  have hp : 0 < q i := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hi
  exact many_ratio hp hn.le (by exact_mod_cast hb)

theorem union_bound {A B C : Finset (Graph n)} (h : A ⊆ B ∪ C) :
    fraction A ≤ fraction B + fraction C := by
  unfold fraction
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr ((card_le_card h).trans (card_union_le _ _))

theorem Peak.available (h : Peak u b) :
    ∃ (s m : ℕ → ℕ) (A : ∀ i, Finset (Graph (u i))),
      covers u b s 0 ∧
      Tendsto (fun i => fraction (A i)ᶜ) atTop (𝓝 0) ∧
      OrderAt u (fun i => (m i:ℝ)/(u i).choose (b i)) 0 ∧
      ∀ i, ∀ G ∈ A i, ∀ T ⊆ seen G (b i), apart T →
        T.card < s i ∧ m i + count (b i) G ≤ (u i-(used T).card).choose (b i) := by
  obtain ⟨s,hs,he⟩ := h.rare
  let q (i : ℕ) := (u i - s i*b i).choose (b i)
  let m := half ∘ q
  have hm := half_order h.large (share h hs)
    (Eventually.of_forall fun _ => Nat.choose_mono _ (Nat.sub_le _ _))
  let A (i : ℕ) := (accident (u i) (b i) (s i) ∪ many (u i) (b i) (m i))ᶜ
  refine ⟨s,m,A,hs,?_,hm,?_⟩
  · have hu := he.add (h.unseen hm)
    rw [zero_add] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun _ => fraction_nonneg _
    exact Eventually.of_forall fun i => union_bound (by simp [A,m,q])
  intro i G hg T ht ha
  have hh := not_or.mp (mem_compl.mp hg ∘ mem_union.mpr)
  have hn := limited hh.1 T ht ha
  have hy : count (b i) G < m i := by
    by_contra! hu
    exact hh.2 (mem_filter.mpr ⟨mem_univ _,hu⟩)
  refine ⟨hn,?_⟩
  apply le_trans _ (show q i ≤ (u i-(used T).card).choose (b i) from
    Nat.choose_mono _ (Nat.sub_le_sub_left (by rw [covered ha]; exact Nat.mul_le_mul_right _ hn.le) _))
  change half (q i) + _ ≤ _
  change count (b i) G < half (q i) at hy
  unfold half at hy ⊢
  omega
end Response.Zigzag
