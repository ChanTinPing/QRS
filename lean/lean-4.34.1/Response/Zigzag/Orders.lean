module

public import Response.Zigzag.Norm
public import Response.Zigzag.SharpRate
@[expose] public section
open Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag

theorem Peak.offers {u b : ℕ → ℕ} {p q : ℝ} (h : Peak u b p)
    (hp : p ≤ 3/2)
    {t d z : ℕ → ℝ} (ht : OrderAt u t q)
    (hq : max q 0 < 1-p/2) (hd : OrderAt u d 1)
    (w : ∀ i, Weight (u i) (b i)) (A : ∀ i, Finset (Graph (u i)))
    (hw : ∀ᶠ i in atTop, ∀ G, Packing (cand (u i) (b i)) (w i G))
    (hm : ∀ᶠ i in atTop, ∀ G (j : Label (u i) (b i)) T, w i G T ≤ w i (plant G j) T)
    (hb : ∀ᶠ i in atTop, ∀ G ∈ A i, ∀ T ∈ (seen G (b i)).powerset,
        ((2:ℝ)^((b i).choose 2) * d i) * w i G T ≤
        (∑ j, offer (w i G) (seen G (b i)) T j)/2 +
          ((2:ℝ)^((b i).choose 2)-1)*(T.card * w i G T)) :
    Tendsto (fun i => fraction (hits (totalLog (w i)) (A i) (z i) (t i))) atTop (𝓝 0) := by
  have hr := ((ht.add (OrderAt.fixed h.large (show 0 < (2:ℝ) by norm_num)) h.large).div hd).nat 2
  have hs := (((OrderAt.fixed h.large (show 0 < (8:ℝ) by norm_num)).mul hr).mul h.amount).zero
    h.large (by push_cast; linarith)
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun i => sq_nonneg (fraction (hits (totalLog (w i)) (A i) (z i) (t i))))
    (by
      filter_upwards [hw,hm,hb,h.sharp_pairs hp,hd.pos,ht.pos] with i hi hj hk hl hn ho
      exact sharp_interval _ _ hn hl (two_way (w i) hi hj (A i) ho.le hk))
  have hu := hh.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hu
  exact squeeze_zero_norm (fun i => (Real.norm_eq_abs _).le) hu
end Response.Zigzag
#print axioms Response.Zigzag.Peak.offers
