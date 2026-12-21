module

public import Response.Zigzag.Coef
@[expose] public section
open Real Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {u j : ℕ → ℕ} {k : ℕ → ℝ}
theorem windows (h : Peak u j) (hk : ∀ᶠ i in atTop, Bracket (u i) (j i) (k i))
    (t z : ℕ → ℝ) {a : ℝ} (ht : OrderAt u t a) (ha : a < 1/2) :
    Tendsto (fun i => fraction (hits (readout (weight (k i) (n := u i) (b := j i)))
      univ (z i) (t i))) atTop (𝓝 0) :=
  h.windows (weights h hk) t z ht ha
end Response.Zigzag.Tilt
