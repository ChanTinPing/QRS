module

public import Response.Zigzag.Good
public import Response.Zigzag.Minimum
@[expose] public section
open Filter Real Finset
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag
variable {u b : ℕ → ℕ} {p : ℝ}

theorem Peak.stock (h : Peak u b p) :
    ∃ l : ℕ → ℕ, ∃ A : ∀ i, Finset (Graph (u i)),
      OrderAt u (fun i => (l i:ℝ)/(u i).choose (b i)) 0 ∧
      Tendsto (fun i => fraction (A i)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, 60*stopAt (u i) (b i)*b i ≤ u i ∧
        ∀ G ∈ A i, l i + count (b i) G ≤
          (u i-3*stopAt (u i) (b i)*b i).choose (b i) := by
  let s i := stopAt (u i) (b i)
  have he : Tendsto (fun i => (s i:ℝ)*b i/u i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h.big)
    · exact Eventually.of_forall fun i => by positivity
    filter_upwards [h.small.pos,(OrderAt.base h.large).pos] with i hb hu
    have hh : (s i:ℝ) ≤ (u i:ℝ)/(b i:ℝ)^2 := Nat.floor_le (by positivity)
    field_simp at hh ⊢
    linarith
  have hs : covers u b (fun i => 3 * s i) 0 := by
    simpa [covers,mul_assoc,mul_div_assoc] using he.const_mul 3
  let q (i : ℕ) := (u i - 3*s i*b i).choose (b i)
  have hl := half_order h.large (share h hs)
    (Eventually.of_forall fun _ => Nat.choose_mono _ (Nat.sub_le _ _))
  refine ⟨fun i => half (q i),fun i => (many (u i) (b i) (half (q i)))ᶜ,hl,?_,?_⟩
  · simp only [compl_compl]
    exact h.unseen hl
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ)<1/60 by norm_num)),
    (OrderAt.base h.large).pos] with i hi hp
  rw [div_lt_iff₀ hp] at hi
  constructor
  · change 60*s i*b i ≤ u i
    exact_mod_cast (show 60*(s i:ℝ)*b i ≤ u i by linarith)
  intro G hG
  have hm : count (b i) G < half (q i) := by
    by_contra! hn
    exact mem_compl.mp hG (mem_filter.mpr ⟨mem_univ _,hn⟩)
  change half (q i) + count (b i) G ≤ q i
  unfold half at hm ⊢
  omega
end Response.Zigzag
