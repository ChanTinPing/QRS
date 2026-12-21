module

public import Response.Regular.OrdinaryWindow
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def cellExponent (k d z : ℝ) :=
  -(z/k)*log (z/k) + d/2*(z/k)*log ((k-2+z)/k)

theorem cell_exponent {k z : ℝ} (hk : 2 < k) (hz : 0 ≤ z) (d : ℝ) :
    cellExponent k d z = (2*Overlap.ordinary k d*z -
      z*log (k*z) + d/2*(z*log (Overlap.kernel k z)))/k := by
  rcases hz.eq_or_lt with h|h
  · rw [← h]
    simp [cellExponent]
  have kp : 0 < k := by linarith
  have a : 0 < k-1 := by linarith
  have b : 0 < k-2+z := by linarith
  unfold cellExponent Overlap.ordinary Overlap.kernel
  rw [log_div h.ne' kp.ne',log_div b.ne' kp.ne',log_div a.ne' kp.ne',
    log_mul kp.ne' h.ne',log_div (by positivity) (by positivity),
    log_mul kp.ne' b.ne',log_pow]
  push_cast
  ring

theorem line_exponent {I : Type} [Fintype I] {x : I → ℝ}
    {k : ℝ} (hk : 2 < k) (d : ℝ) (row : Overlap.Row k x) :
    (∑ i, cellExponent k d (x i)) = (2*Overlap.ordinary k d + Overlap.G k d x)/k := by
  simp_rw [fun i => cell_exponent hk (row.nn i) d]
  simp only [div_eq_mul_inv _ k,← Finset.sum_mul]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,row.total,mul_one,Overlap.G,row.rel_eq (by linarith),Overlap.bonus]
  ring

theorem matrix_exponent {I : Type} [Fintype I] {x : I → I → ℝ}
    {k : ℝ} (hk : 2 < k) (d : ℝ) (card : k = Fintype.card I)
    (h : Overlap.Bistochastic x) :
    (∑ i, ∑ j, cellExponent k d (x i j)) =
      2*Overlap.ordinary k d + (∑ i, Overlap.G k d (x i))/k := by
  have r (i) : Overlap.Row k (x i) := ⟨card,h.nn i,h.row i⟩
  simp_rw [fun i => line_exponent hk d (r i)]
  simp only [div_eq_mul_inv _ k,← Finset.sum_mul]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,← card,add_mul,mul_comm k,mul_assoc,mul_inv_cancel₀ (by linarith : k ≠ 0),mul_one]

end Response.Regular
