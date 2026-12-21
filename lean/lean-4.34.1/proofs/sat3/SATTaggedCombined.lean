module

public import SATTaggedGram
@[expose] public section

/-! The reference row pays every surviving adjacent product and square. -/
noncomputable section
namespace Response.SATSign.Tagged
open Finset Filter Topology

def estimate (H h : ℝ) (p q : ℕ → ℝ) (J : ℕ) : ℝ :=
  cell H h (p 0) (p 1) (q 0) (q 1) 0 +
  cell H h (p 1) (p 2) (q 1) (q 2) (1/2) +
  cell H h (p 2) (p 3) (q 2) (q 3) (2/3)/2 +
  ∑ i ∈ range J, cell H h (p (i+3)) (p (i+3)) (q (i+3)) (q (i+3)) 1

theorem estimate_le (x : ℕ → ℕ → ℝ) (p q : ℕ → ℝ) (J : ℕ)
    {H h B : ℝ} (hh : 0 < h) (hcap : H-x 0 0^2 ≤ h)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hx : ∀ j t, 0 ≤ x j t) (hx0 : ∀ j t, x j t ≤ x 0 t)
    (hzero : ∀ j, x j 0 = p j*x 0 0)
    (hr : ∀ j t, 0 ≤ x j t-p j*x 0 t)
    (hs : ∀ j t : ℕ, (j:ℝ)*(x (j+1) t-p (j+1)*x 0 t) ≤
      ((j:ℝ)+1)*(x j t-p j*x 0 t))
    (hH : HasSum (fun t => x 0 t^2) H)
    (hQ : ∀ j, q j ≤ ∑' t, (x j t-p j*x 0 t)*x 0 t)
    (hBudget : ∀ N, (∑ t ∈ range N, (x 0 t*x 1 t + x 1 t*x 2 t + x 2 t*x 3 t/2 +
       (∑ i ∈ range J, (x (i+3) t)^2))) ≤ B) :
    estimate H h p q J ≤ B := by
  let T (i k N : ℕ) := ∑ t ∈ range N, x i t*x k t
  let limit (i k : ℕ) := ∑' t, x i t*x k t
  have hT (i k : ℕ) : Tendsto (T i k) atTop (𝓝 (limit i k)) := by
    have hsum : Summable (fun t => x i t*x k t) :=
      hH.summable.of_nonneg_of_le (fun t => mul_nonneg (hx i t) (hx k t))
        fun t => by rw [sq]; exact mul_le_mul (hx0 i t) (hx0 k t) (hx k t) (hx 0 t)
    exact hsum.hasSum.tendsto_sum_nat
  have hU : limit 0 1 + limit 1 2 + limit 2 3/2 +
      (∑ i ∈ range J, limit (i+3) (i+3)) ≤ B := by
    refine le_of_tendsto' ((((hT 0 1).add (hT 1 2)).add ((hT 2 3).div_const 2)).add
      (tendsto_finsetSum (range J) (fun i _ => hT (i+3) (i+3)))) ?_
    intro N
    have ha := hBudget N
    simp only [sum_add_distrib,← Finset.sum_div,sq] at ha
    rw [Finset.sum_comm (s:=range N) (t:=range J)] at ha
    exact ha
  have hcap' (i k : ℕ) (w : ℝ) (hw : 0 ≤ w)
      (hcmp : ∀ t, w*(x k t-p k*x 0 t) ≤ x i t-p i*x 0 t) :
      cell H h (p i) (p k) (q i) (q k) w ≤ limit i k :=
    cell_limit hh hcap (hp i) (hp k) hw (hx 0) (hx0 i) (hx0 k) (hr k) (hzero k) hcmp hH
      (hQ i) (hQ k) (hq k)
  have h₀ := hcap' 0 1 0 le_rfl (fun t => by rw [zero_mul]; exact hr 0 t)
  have h₁ := hcap' 1 2 (1/2) (by norm_num) (fun t => by
    have hm := hs 1 t
    norm_num at hm
    linarith only [hm])
  have h₂ := hcap' 2 3 (2/3) (by norm_num) (fun t => by
    have hm := hs 2 t
    norm_num at hm
    linarith only [hm])
  refine le_trans (add_le_add (add_le_add (add_le_add h₀ h₁)
    (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2))) ?_) hU
  exact sum_le_sum fun i _ => hcap' (i+3) (i+3) 1 zero_le_one (fun _ => by rw [one_mul])

#print axioms estimate_le
end Response.SATSign.Tagged
