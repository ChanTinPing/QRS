module

public import Response.Zigzag.Power
@[expose] public section
open Filter Real
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag
theorem slow (P : ℕ → ℝ → Prop) (h : ∀ ε > 0, ∀ᶠ i in atTop, P i ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ i, 0 < δ i) ∧ ∀ᶠ i in atTop, P i (δ i) := by
  let r (j : ℕ) := 1/((j:ℝ)+1)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  let Q (i j : ℕ) := P i (r j)
  let J (i : ℕ) := Nat.findGreatest (Q i) i
  have ht : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j,h _ (hr j)] with i hi hj
    exact Nat.le_findGreatest (P := Q i) hi hj
  refine ⟨r ∘ J,tendsto_one_div_add_atTop_nhds_zero_nat.comp ht,fun _ => hr _,?_⟩
  filter_upwards [h _ (hr 0)] with i hi
  exact Nat.findGreatest_spec (P := Q i) (Nat.zero_le i) hi
end Response.Zigzag
