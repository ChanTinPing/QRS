module

public import Response.Overlap.UnitCost
public import Response.Overlap.Flat
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → ℝ} {k d R b c v r : ℝ}

theorem Row.deficit (h : Row k x) (hk : 0 < k) :
    k * ∑ i, max (1/k-x i) 0 ^ 2 ≤ 2*rel k x := by
  unfold rel
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => unit_lower hk (h.nn i)

theorem Row.nonneg (h : Row k x) (hk : 0 < k) : 0 ≤ rel k x := by
  apply sum_nonneg
  intro i _
  simpa using test (h.nn i) (show 0 < 1/k by positivity) 0

theorem Row.uniform (h : Row k x) (hk : 2 < k) (hd : 0 ≤ d) (hb : 0 < b)
    (h1 : 2*b ≤ k) (h2 : b*r+1 ≤ log (k/(4*b))) (hr : ∀ i, x i ≤ r)
    (hc : 0 ≤ c) (hp : price k d ≤ c*b)
    (hR : R ≤ G k d x + v*rel k x) :
    R ≤ -(1-c-v)*rel k x := by
  have ht : bonus k d x ≤ c*rel k x := by
    apply (h.quadratic hk hd).trans
    unfold rel
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (unit_cost (by linarith) (h.nn i) (hr i) hb h1 h2) hc
  unfold G at hR
  linarith

theorem Row.small (h : Row k x) (hk : 2 < k) (hd : 0 ≤ d) (hb : 0 < b)
    (h1 : 2*b ≤ k) (h2 : b*0.001+1 ≤ log (k/(4*b))) (hr : ∀ i, x i ≤ 0.001)
    (hp : price k d ≤ 0.1*b) (hR : R ≤ G k d x + 0.02*rel k x) :
    Flat k x R := by
  have hx : 0 < k := by linarith
  apply flat hr hx
  have hu := h.uniform hk hd hb h1 h2 hr (by norm_num : (0:ℝ) ≤ 0.1) hp hR
  linarith [h.deficit hx]

theorem Row.far (h : Row k x) (hk : 2 < k) (hd : 0 ≤ d) (hb : 0 < b)
    (h1 : 2*b ≤ k) (h2 : b*r+1 ≤ log (k/(4*b))) (hr : ∀ i, x i ≤ r)
    (hc : 0 ≤ c) (hp : price k d ≤ c*b)
    (hR : R ≤ G k d x + v*rel k x)
    (hv : c+v ≤ 1) (j : I) (t : ℝ)
    (ht : 1 ≤ (1-c-v)*(t*x j - 1/k*(exp t-1))) : R ≤ -1 := by
  have hy : 0 < 1/k := one_div_pos.mpr (by linarith)
  have he : t*x j - 1/k*(exp t-1) ≤ rel k x := by
    apply (test (h.nn j) hy t).trans
    exact single_le_sum (f := fun i => divCost (x i) (1/k))
      (fun i _ => by simpa using test (h.nn i) hy 0) (mem_univ j)
  have hu := h.uniform hk hd hb h1 h2 hr hc hp hR
  linarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1-c-v)]
end Response.Overlap
