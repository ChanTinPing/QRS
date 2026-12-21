module

public import ERFactoryShortfall
@[expose] public section

/-! A deterministic growing cutoff for any finite sequence of macro
sizes. The fluctuation scale is the square root of the product of the
endpoint density and the relative block size. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real
open scoped Topology

def cutoff (b : ℕ → ℕ) (i : ℕ) :=
  Nat.findGreatest (fun j => (b j)^2 ≤ host i) i

theorem cutoff_top (b : ℕ → ℕ) : Tendsto (cutoff b) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop ((b j)^2)] with i hi hb
  exact Nat.le_findGreatest (P:=fun a => (b a)^2 ≤ host i) hi (by unfold host; omega)

theorem cutoff_small (b : ℕ → ℕ) :
    Tendsto (fun i => (b (cutoff b i):ℝ) / host i) atTop (𝓝 0) := by
  have large : Tendsto host atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop j).mono fun _ h => by unfold host; omega
  have inv : Tendsto (fun i => (host i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp large)
  have lim := inv.sqrt
  rw [sqrt_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [large.eventually (eventually_ge_atTop ((b 0)^2))] with i hi
  have h : b (cutoff b i) ^ 2 ≤ host i :=
    Nat.findGreatest_spec (P:=fun j => (b j)^2 ≤ host i) (Nat.zero_le i) hi
  have hp : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  apply le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity), sq (host i:ℝ), ← mul_assoc, inv_mul_cancel₀ hp.ne',one_mul]
  exact_mod_cast h

theorem macro_scale {d : ℝ} {a b : ℕ → ℕ}
    (dense : Tendsto (fun i => 2*((a i*b i:ℕ):ℝ) / host i) atTop (𝓝 d))
    (small : Tendsto (fun i => (b i:ℝ) / host i) atTop (𝓝 0)) :
    Tendsto (fun i => √((a i:ℝ)*((2*b i:ℕ):ℝ)^2/2) / host i) atTop (𝓝 0) := by
  have lim := (dense.mul small).sqrt
  rw [mul_zero,sqrt_zero] at lim
  refine lim.congr fun i => ?_
  conv_rhs => rhs; rw [← sqrt_sq (Nat.cast_nonneg (α:=ℝ) (host i))]
  rw [← sqrt_div (by positivity)]
  congr 1
  push_cast
  ring

#print axioms cutoff_small
#print axioms macro_scale
end Response.ERLower.Macro
