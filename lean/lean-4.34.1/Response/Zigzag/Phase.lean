module

public import Response.Zigzag.Diagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Sequences
@[expose] public section
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag
def phase (n : ℕ) := Int.fract (alphaZero n)
def Tracking := Tendsto (fun n => theta n - phase n) atTop (𝓝 0)

theorem assemble (ht : Tracking) {p : ℕ → ℝ} {b : ℝ}
    (h : ∀ (u : ℕ → ℕ), Tendsto u atTop atTop →
      ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (phase ∘ u) atTop (𝓝 t) →
      Tendsto (theta ∘ u) atTop (𝓝 t) → Tendsto (p ∘ u) atTop (𝓝 b)) :
    Tendsto p atTop (𝓝 b) := by
  refine tendsto_of_subseq_tendsto fun v hv => ?_
  have he (i : ℕ) : phase (v i) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨t,ht',w,hw,he'⟩ := isCompact_Icc.tendsto_subseq he
  have hu := hv.comp hw.tendsto_atTop
  refine ⟨w,h (v ∘ w) hu t ht' he' ?_⟩
  have H := (ht.comp hu).add he'
  simp only [Function.comp_def,sub_add_cancel,zero_add] at H
  exact H

variable {u : ℕ → ℕ} {s t : ℝ}
theorem slack (hu : Tendsto u atTop atTop) (hs : 0 < s)
    (he : Tendsto (theta ∘ u) atTop (𝓝 t)) :
    ∀ᶠ i in atTop, 2 * (u i : ℝ) ^ (zig t + s/2) ≤ width (u i) s ∧
      width (u i) (-s) ≤ (u i : ℝ) ^ (zig t - s/2) := by
  have hv : Tendsto (fun i => (u i : ℝ) ^ (s/4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < s/4)).comp (tendsto_natCast_atTop_atTop.comp hu)
  filter_upwards [hv.eventually (eventually_ge_atTop 2),
    hu.eventually (eventually_ge_atTop 1), (Metric.tendsto_nhds.mp he) (s/2) (by positivity)]
    with i hi hn he'
  rw [Real.dist_eq,Function.comp_apply] at he'
  have hz := abs_le.mp ((zig_distance (theta (u i)) t).trans
    (show |theta (u i)-t|/2 ≤ s/4 by linarith))
  have hn' : 1 ≤ (u i:ℝ) := by exact_mod_cast hn
  constructor
  · apply (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (u i:ℝ) ^ (zig t + s/2))).trans
    rw [← Real.rpow_add (by linarith : 0 < (u i:ℝ))]
    exact rpow_le_rpow_of_exponent_le hn' (by linarith)
  exact rpow_le_rpow_of_exponent_le hn' (by linarith)
end Response.Zigzag
