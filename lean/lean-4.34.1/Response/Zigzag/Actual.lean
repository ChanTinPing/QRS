module

public import Response.Zigzag.MixedLower
public import Response.Zigzag.Shift
@[expose] public section
open Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {u b m : ℕ → ℕ} {p : ℝ}

theorem smaller_cutoff (h : Peak u b p) (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) :
    ∀ᶠ i in atTop, m i ≤ stopAt (u i) (b i) := by
  have hh := (h.limit_size.nat 2)
  filter_upwards [hm,(OrderAt.base h.large).smaller hh h.large (by norm_num)]
    with i hi hj
  have hx : u i < stopAt (u i) (b i)^2 := by exact_mod_cast hj
  exact le_of_not_gt fun hn => (hi.trans_lt hx).not_ge (Nat.pow_le_pow_left hn.le _)

theorem lower_side (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 p))
    (h0 : 0 ≤ p) (h1 : p ≤ 1/2)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i)
    (hc : MixedComparison u (fun i => cap (u i)-1) m (1+p))
    {s : ℝ} (hs : 0 < s) (a : ℕ → ℝ) :
    Tendsto (fun i => prob (u i) (fun x => x ∈ Set.Icc (a i) (a i + (u i:ℝ)^(zig p - s)))) atTop (𝓝 0) := by
  have hh := peak_previous hu hp
  rw [show zig p = 1-(1+p)/2 by unfold zig; rw [max_eq_right (by linarith)]; ring]
  exact mix_lower hh (by linarith) (by linarith) (smaller_cutoff hh hm) hc hs a
end Response.Zigzag.Tilt
#print axioms Response.Zigzag.Tilt.lower_side
