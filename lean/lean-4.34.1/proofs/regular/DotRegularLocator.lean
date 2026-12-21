module

public import DotRegularNegative
public import Response.Regular.Boundary
@[expose] public section

/-! Instantiate the direct regular negative theorem at the project's actual
bracketed boundary parameter. -/

open Filter Real
open scoped Topology
noncomputable section
namespace Response.Regular.DotOuter

theorem negative_warning_root {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d)
    {p : ℝ} (root : warningRoot k d p) (hn : warningRate k d p < 0) :
    Tendsto (cdf d k) (admissible d) (𝓝 0) := by
  have kr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have positive : 0 < (k:ℝ) := by linarith
  have sub : 0 < (k:ℝ)-1 := by linarith
  obtain ⟨lo,hi⟩ := root.1
  have bot : 0 < endpoint k (3/5) := by
    unfold endpoint
    refine div_pos (sub_pos.mpr ?_) positive
    exact (div_lt_iff₀ sub).mpr (by linarith)
  have hp : 0 < p := bot.trans_le lo
  have hi' : (k:ℝ)*p ≤ 1-(2:ℝ)/5/((k:ℝ)-1) := by
    unfold endpoint at hi
    simpa [mul_comm] using (le_div_iff₀ positive).mp hi
  have cap : (k:ℝ)*p < 1 := by
    linarith [div_pos (by norm_num : (0:ℝ)<2/5) sub]
  exact regular_negative_by_occupancy (by omega) (by omega) hp cap hn

theorem negative_locator_direct :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d → d=locator k → ∀ p,
      warningRoot k d p → warningRate k d p < 0 →
      Tendsto (cdf d k) (admissible d) (𝓝 0) := by
  filter_upwards [eventually_ge_atTop (3:ℕ)] with k hk
  intro d hd _ p hp hn
  exact negative_warning_root hk hd hp hn

#print axioms negative_warning_root
#print axioms negative_locator_direct
end Response.Regular.DotOuter

