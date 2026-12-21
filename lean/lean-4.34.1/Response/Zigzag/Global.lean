module

public import Response.Zigzag.Phase
@[expose] public section
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag

def LocalWindow (u : ℕ → ℕ) (t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    (∃ c : ℕ → ℝ, Tendsto (fun i => prob (u i)
      (fun x => |x - c i| ≤ (u i:ℝ) ^ (zig t + s))) atTop (𝓝 1)) ∧
    (∀ a : ℕ → ℝ, Tendsto (fun i => prob (u i)
      (fun x => x ∈ Set.Icc (a i) (a i + (u i:ℝ) ^ (zig t - s)))) atTop (𝓝 0))

def Phases : Prop :=
  ∀ (u : ℕ → ℕ), Tendsto u atTop atTop → ∀ t ∈ Set.Icc (0:ℝ) 1,
    Tendsto (phase ∘ u) atTop (𝓝 t) → LocalWindow u t

set_option maxHeartbeats 400000 in
theorem full_sequence (ht : Tracking) (h : Phases) : Conjecture10 := by
  constructor
  · apply diagonal
    intro s hs
    apply assemble ht
    intro u hu t ha hp he
    obtain ⟨c,hc⟩ := (h u hu t ha hp (s/2) (by positivity)).1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
    · filter_upwards [slack hu hs he,hc.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
        with i hi hc'
      apply (shift (Classical.choose_spec (has_median (u i))) hc').trans
      change prob (u i) _ ≤ prob (u i) (fun x => |x-middle (u i)| ≤ width (u i) s)
      apply mono (n := u i)
      intro x hx
      exact le_trans hx hi.1
    exact Eventually.of_forall fun i => prob_le (n := u i) (fun x => |x - middle (u i)| ≤ width (u i) s)
  intro s hs a
  apply assemble ht
  intro u hu t ha hp he
  have hc := (h u hu t ha hp (s/2) (by positivity)).2 (a ∘ u)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
  · exact Eventually.of_forall fun i => prob_nonneg (n := u i) (fun x => x ∈ Set.Icc (a (u i)) (a (u i) + width (u i) (-s)))
  filter_upwards [slack hu hs he] with i hi
  simp only [Function.comp_apply]
  apply mono (n := u i)
  exact fun x hx => ⟨hx.1,hx.2.trans (add_le_add_right hi.2 _)⟩
end Response.Zigzag
