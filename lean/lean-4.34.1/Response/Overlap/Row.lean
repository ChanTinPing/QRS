module

public import Response.Overlap.Quad
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Overlap
variable {I : Type} [Fintype I] {x : I → ℝ} {k d : ℝ}
structure Row (k : ℝ) (x : I → ℝ) : Prop where
  card : k = Fintype.card I
  nn : ∀ i, 0 ≤ x i
  total : ∑ i, x i = 1

def kernel (k z : ℝ) := k*(k-2+z)/(k-1)^2
def rel (k : ℝ) (x : I → ℝ) := ∑ i, divCost (x i) (1/k)
def bonus (k d : ℝ) (x : I → ℝ) := d/2 * ∑ i, x i * log (kernel k (x i))
def G (k d : ℝ) (x : I → ℝ) := -rel k x + bonus k d x
def ordinary (k d : ℝ) := log k + d/2*log ((k-1)/k)
def price (k d : ℝ) := d/2*(k/(k-1)^2)

theorem Row.rel_eq (h : Row k x) (hk : 0 < k) :
    rel k x = ∑ i, x i * log (k*x i) := by
  unfold rel divCost
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,
    nsmul_eq_mul,card_univ,← h.card,h.total,mul_one_div_cancel hk.ne',sub_add_cancel]
  simp only [one_div,div_inv_eq_mul,mul_comm _ k]

theorem Row.entropy (h : Row k x) (hk : 0 < k) :
    rel k x = log k + ∑ i, x i * log (x i) := by
  rw [h.rel_eq hk]
  have he : ∑ i, x i * log k = log k := by rw [← sum_mul,h.total,one_mul]
  conv_rhs => arg 1; rw [← he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (h.nn i).eq_or_lt with hz|hp
  · simp [← hz]
  rw [log_mul hk.ne' hp.ne',mul_add]

theorem Row.quadratic (h : Row k x) (hk : 2 < k) (hd : 0 ≤ d) :
    bonus k d x ≤ ∑ i, price k d * (x i-1/k)^2 := by
  have hp : 0 < k := by linarith
  have hm : 0 < k-1 := by linarith
  have he (i : I) : x i * log (kernel k (x i)) ≤
      k/(k-1)^2 * ((x i-1/k)^2 + (1/k)*(x i-1/k)) := by
    have hh : 0 < k-2+x i := by linarith [h.nn i]
    have hi : 0 < kernel k (x i) := by unfold kernel; positivity
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hi) (h.nn i)).trans_eq
    unfold kernel
    field_simp
    ring
  have ht := sum_le_sum (s := univ) (fun i _ => he i)
  have hs : ∑ i, (x i - 1/k) = 0 := by
    rw [sum_sub_distrib,h.total,sum_const,nsmul_eq_mul,card_univ,← h.card,
      mul_one_div_cancel hp.ne',sub_self]
  rw [← mul_sum,sum_add_distrib,← mul_sum,hs,mul_zero,add_zero] at ht
  unfold bonus price
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)
end Response.Overlap
