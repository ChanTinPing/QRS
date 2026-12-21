module

public import Response.Zigzag.Median
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag

def near (n : ℕ) (s : ℝ) := prob n (fun x => |x - middle n| ≤ width n s)

def Fixed : Prop := ∀ s : ℝ, 0 < s → Tendsto (fun n => near n s) atTop (𝓝 1)

theorem diagonal (h : Fixed) : Upper := by
  let s (j : ℕ) : ℝ := 1 / ((j:ℝ) + 1)
  have hs (j : ℕ) : 0 < s j := by unfold s; positivity
  let P (n j : ℕ) := 1 - s j ≤ near n (s j)
  have hp (j : ℕ) : ∀ᶠ n in atTop, P n j :=
    (h _ (hs j)).eventually (le_mem_nhds (by linarith [hs j] : 1 - s j < 1))
  let J (n : ℕ) := Nat.findGreatest (P n) n
  have ht : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j,hp j] with n hn hn'
    exact Nat.le_findGreatest hn hn'
  have hz : Tendsto (s ∘ J) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  refine ⟨middle,s ∘ J,fun n => Classical.choose_spec (has_median n),hz,?_⟩
  have hx : Tendsto (fun n => 1 - (s ∘ J) n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hx tendsto_const_nhds
  · filter_upwards [hp 0] with n hn
    exact Nat.findGreatest_spec (P := P n) (Nat.zero_le n) hn
  exact Eventually.of_forall fun n => prob_le _

theorem zig_floor (t : ℝ) : 1/4 ≤ zig t := by
  unfold zig
  linarith [le_max_left t (1-t),le_max_right t (1-t)]

theorem zig_distance (t u : ℝ) : |zig t - zig u| ≤ |t-u|/2 := by
  have h := abs_le.mp (le_refl |t-u|)
  unfold zig
  rw [abs_le]
  constructor <;> rcases le_total t (1-t) with a|a <;>
    rcases le_total u (1-u) with b|b <;> simp only [max_eq_left,max_eq_right,a,b] <;> linarith
end Response.Zigzag
