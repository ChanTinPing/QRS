module

public import SATTaggedFinite
@[expose] public section

/-! A residual has zero coordinate at column zero. Hence its projection
cost has denominator H-c² rather than H. The adjacent-row coefficient is
only needed on the first two adjacent pairs. -/
noncomputable section
namespace Response.SATSign.Tagged
open Finset Filter Topology

def cell (H h p q u v w : ℝ) := H*p*q + p*v + q*u + w*(v^2/h)

theorem cell_finite {x y z : ℕ → ℝ} (N : ℕ)
    {h p q u v w : ℝ} (hh : 0 < h)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hy : ∀ t, 0 ≤ y t-q*x t) (hy0 : y 0=q*x 0)
    (hz : ∀ t, w*(y t-q*x t) ≤ z t-p*x t)
    (hx : ∑ t ∈ range N, x (t+1)^2 ≤ h)
    (hu : u ≤ ∑ t ∈ range (N+1), (z t-p*x t)*x t)
    (hv : v ≤ ∑ t ∈ range (N+1), (y t-q*x t)*x t) (hn : 0 ≤ v) :
    cell (∑ t ∈ range (N+1), x t^2) h p q u v w ≤
      ∑ t ∈ range (N+1), z t*y t := by
  let e (t : ℕ) := y t-q*x t
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (range N) (fun t => e (t+1)) (fun t => x (t+1))
  have h₁ : v ≤ ∑ t ∈ range N, e (t+1)*x (t+1) := by
    rw [sum_range_succ',hy0,sub_self,zero_mul,add_zero] at hv
    exact hv
  have h₂ : v^2/h ≤ ∑ t ∈ range (N+1), (y t-q*x t)^2 := by
    rw [sum_range_succ',hy0,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    exact (div_le_iff₀ hh).2 (((pow_le_pow_left₀ hn h₁ 2).trans hC).trans
      (mul_le_mul_of_nonneg_left hx (sum_nonneg fun _ _ => sq_nonneg _)))
  have h₃ : ∑ t ∈ range (N+1), (p*q*x t^2 + p*((y t-q*x t)*x t) +
      q*((z t-p*x t)*x t) + w*(y t-q*x t)^2) ≤ ∑ t ∈ range (N+1), z t*y t := by
    apply sum_le_sum
    intro t _
    linarith only [mul_le_mul_of_nonneg_right (hz t) (hy t)]
  simp only [sum_add_distrib,← Finset.mul_sum] at h₃
  unfold cell
  linarith only [h₃,mul_le_mul_of_nonneg_left hu hq,mul_le_mul_of_nonneg_left hv hp,
    mul_le_mul_of_nonneg_left h₂ hw]

theorem cell_limit {x y z : ℕ → ℝ}
    {H h p q u v w : ℝ} (hh : 0 < h) (hcap : H-x 0^2 ≤ h)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hx : ∀ t, 0 ≤ x t)
    (hzy : ∀ t, z t ≤ x t) (hyx : ∀ t, y t ≤ x t)
    (hy : ∀ t, 0 ≤ y t-q*x t) (hy0 : y 0=q*x 0)
    (hz : ∀ t, w*(y t-q*x t) ≤ z t-p*x t)
    (hH : HasSum (fun t => x t^2) H)
    (hu : u ≤ ∑' t, (z t-p*x t)*x t)
    (hv : v ≤ ∑' t, (y t-q*x t)*x t) (hn : 0 ≤ v) :
    cell H h p q u v w ≤ ∑' t, z t*y t := by
  let T (f : ℕ → ℝ) (N : ℕ) := ∑ t ∈ range (N+1), f t
  have hT {f : ℕ → ℝ} {r : ℝ} (hf : HasSum f r) :
      Tendsto (T f) atTop (𝓝 r) :=
    hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hD {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) (hfx : ∀ t, f t ≤ x t) :
      Summable (fun t => f t*x t) :=
    hH.summable.of_nonneg_of_le (fun t => mul_nonneg (hf t) (hx t))
      fun t => by rw [sq]; exact mul_le_mul_of_nonneg_right (hfx t) (hx t)
  have hY := hD hy (fun t => (sub_le_self _ (mul_nonneg hq (hx t))).trans (hyx t))
  have hZ := hD (fun t => (mul_nonneg hw (hy t)).trans (hz t))
    (fun t => (sub_le_self _ (mul_nonneg hp (hx t))).trans (hzy t))
  have hV := (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).min (hT hY.hasSum)
  rw [min_eq_left hv] at hV
  have hU := (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u)).min (hT hZ.hasSum)
  rw [min_eq_left hu] at hU
  have hS : Summable (fun t => z t*y t) := by
    apply hH.summable.of_nonneg_of_le
    · intro t
      exact mul_nonneg ((mul_nonneg hp (hx t)).trans
        (sub_nonneg.mp ((mul_nonneg hw (hy t)).trans (hz t))))
        ((mul_nonneg hq (hx t)).trans (sub_nonneg.mp (hy t)))
    · intro t
      rw [sq]
      exact mul_le_mul (hzy t) (hyx t)
        ((mul_nonneg hq (hx t)).trans (sub_nonneg.mp (hy t))) (hx t)
  refine le_of_tendsto_of_tendsto' ((((((hT hH).mul_const p).mul_const q).add
    (hV.const_mul p)).add (hU.const_mul q)).add
      (((hV.pow 2).div_const h).const_mul w)) (hT hS.hasSum) ?_
  intro N
  refine cell_finite N hh hp hq hw hy hy0 hz ?_ (min_le_right _ _) (min_le_right _ _) ?_
  · have ha := hH.summable.sum_le_tsum (range (N+1)) (fun t _ => sq_nonneg _)
    rw [hH.tsum_eq,sum_range_succ'] at ha
    linarith only [ha,hcap]
  · exact le_min hn (sum_nonneg fun t _ => mul_nonneg (hy t) (hx t))

#print axioms cell_limit
end Response.SATSign.Tagged
