module

public import ZigzagProfileLow
public import Response.Zigzag.Inversion
@[expose] public section

/-! Both statements of the original conjecture along every
sequence in the open lower regime, including the phase endpoints. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair

theorem lower_window {u : ℕ → ℕ} {p : ℝ} (hu : Tendsto u atTop atTop)
    (hp : 0 ≤ p) (hp' : p < 1/3) (ht : Tendsto (phase ∘ u) atTop (𝓝 p)) :
    LocalWindow u p := by
  have hh := peak_previous hu ht
  have hx : 1 ≤ 1+p := by linarith
  have hy : 1+p < 4/3 := by linarith
  have hm := Root.layer_fit u (1+p)
  have hc := Root.of_above hh hx hy.le (low_above hh hx hy hm)
  exact Mixed.low_phase hu ht hp (by linarith) hm (Root.transfer hh hx hy.le hm hc)

theorem right_endpoint {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (ht : Tendsto (phase ∘ u) atTop (𝓝 1)) : LocalWindow u 1 := by
  have hh := High.peak hu ht
  have he := low_above (M:=fun _ => 0) hh le_rfl (by norm_num) (Eventually.of_forall (by simp))
  exact Tilt.right hu ht (Root.endpoint hh (Root.single_of_above hh le_rfl (by norm_num) he))

#print axioms lower_window
#print axioms right_endpoint
end Response.Zigzag.Replica.Profile
