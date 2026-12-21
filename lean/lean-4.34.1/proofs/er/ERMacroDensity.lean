module

public import ERMacroBlock
@[expose] public section

/-! Rounding the number of macros loses strictly less than one macro of
sockets. Thus the host has the prescribed asymptotic average degree. -/
noncomputable section
namespace Response.ERLower.Macro
open Finset Filter Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology

theorem size_bounds {d : ℝ} (hd : 0 < d) (K i : ℕ) :
    0 ≤ d - 2*(M d K i:ℝ)/(host i:ℝ) ∧
    d - 2*(M d K i:ℝ)/(host i:ℝ) < 2 * ((B K:ℝ)/(host i:ℝ)) := by
  have hh : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  have hb : 0 < (B K:ℝ) := by exact_mod_cast B_pos K
  have h : (N d K i:ℝ) ≤ (host i:ℝ)*d/(2*B K) := Nat.floor_le (by positivity)
  have l : (host i:ℝ)*d/(2*B K) < (N d K i:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_lt_iff₀ (by positivity)] at l
  rw [M,Nat.cast_mul]
  constructor
  · rw [sub_nonneg,div_le_iff₀ hh]
    linarith only [h]
  · rw [← mul_div_assoc,sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hh]
    linarith only [l]

theorem density {d : ℝ} (hd : 0 < d) (K : ℕ → ℕ)
    (hB : Tendsto (fun i => (B (K i):ℝ)/host i) atTop (𝓝 0)) :
    Tendsto (fun i => 2*(M d (K i) i:ℝ)/host i) atTop (𝓝 d) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hB.eventually (gt_mem_nhds (half_pos he))] with i hi
  obtain ⟨low,high⟩ := size_bounds hd (K i) i
  rw [dist_comm,Real.dist_eq,abs_of_nonneg low]
  exact high.trans (by linarith only [hi])

end Response.ERLower.Macro
