module

public import Response.Regular.PivotQuadratic
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {u : ι → ℝ} {a p : ℝ}

theorem cost_limit (hu : Tendsto u l (𝓝 p)) (hp : 0 < p)
    (delta : Tendsto (fun i => √(N i:ℝ)*(u i-p)) l (𝓝 a)) :
    Tendsto (fun i => (N i:ℝ)*cost (u i) p) l (𝓝 (a^2/(2*p))) := by
  have y (v : ι → ℝ) (hv : Tendsto v l (𝓝 p)) :
      Tendsto (fun i => (N i:ℝ)*((u i-p)^2/(2*v i))) l (𝓝 (a^2/(2*p))) := by
    refine ((delta.pow 2).div (hv.const_mul 2) (by positivity)).congr' ?_
    exact Eventually.of_forall fun i => by
      simp only [Pi.div_apply,mul_pow,sq_sqrt (Nat.cast_nonneg _),mul_div_assoc]
  have low := y (fun i => max (u i) p) (by simpa using hu.max (tendsto_const_nhds (x:=p)))
  have high := y (fun i => min (u i) p) (by simpa using hu.min (tendsto_const_nhds (x:=p)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [hu.eventually (lt_mem_nhds hp)] with i hi
    exact mul_le_mul_of_nonneg_left (quadratic hi hp).1 (Nat.cast_nonneg _)
  · filter_upwards [hu.eventually (lt_mem_nhds hp)] with i hi
    exact mul_le_mul_of_nonneg_left (quadratic hi hp).2 (Nat.cast_nonneg _)

variable {X : Type} [Fintype X]

theorem divergence_limit {u : ι → X → ℝ} {a p : X → ℝ}
    (hu : ∀ x, Tendsto (fun i => u i x) l (𝓝 (p x)))
    (hp : ∀ x, 0 ≤ p x)
    (zero : ∀ x, p x = 0 → ∀ᶠ i in l, u i x = 0)
    (delta : ∀ x, Tendsto (fun i => √(N i:ℝ)*(u i x-p x)) l (𝓝 (a x))) :
    Tendsto (fun i => (N i:ℝ)*∑ x, cost (u i x) (p x)) l
      (𝓝 (∑ x, a x ^ 2/(2*p x))) := by
  simp only [mul_sum]
  refine tendsto_finsetSum _ fun x _ => ?_
  rcases (hp x).eq_or_lt with h|h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [zero x h.symm] with i hi
    simp [hi,← h,cost]
  exact cost_limit (hu x) h (delta x)

end Response.Regular.Pivot
