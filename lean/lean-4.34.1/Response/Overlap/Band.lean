module

public import Response.Overlap.RowBound
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Overlap

structure Band (k d δ b c v : ℝ) : Prop where
  pos : 0 < δ
  top : δ ≤ 0.001
  cap : 100*exp 2*δ ≤ 0.05
  cost : 0 < b
  floor : 2*b ≤ k
  tail : b*(1-δ)+1 ≤ log (k/(4*b))
  coeff : 0 ≤ c
  cover : price k d ≤ c*b
  loss : c+v ≤ 1
  gap : 1 ≤ (1-c-v)*(δ*log k-1)
  slack : 0 ≤ v
  allowance : v ≤ 0.02

variable {I : Type} [Fintype I] {x : I → ℝ} {k d δ b c v R : ℝ}
theorem Band.far (B : Band k d δ b c v) (h : Row k x) (hk : 2 < k) (hd : 0 ≤ d)
    (hR : R ≤ G k d x + v*rel k x)
    (hm : ∀ i, x i ≤ 1-δ) (j : I) (hj : δ ≤ x j) : R ≤ -1 := by
  have hp : 0 < k := by linarith
  have hl : 0 ≤ log k := log_nonneg (by linarith)
  apply h.far hk hd B.cost B.floor B.tail hm B.coeff B.cover hR B.loss j (log k)
  apply B.gap.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith [B.loss])
  rw [exp_log hp,mul_sub,one_div_mul_cancel hp.ne']
  linarith [mul_le_mul_of_nonneg_right hj hl,show 0 < 1/k by positivity]
end Response.Overlap
