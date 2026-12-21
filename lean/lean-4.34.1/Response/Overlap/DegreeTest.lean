module

public import Response.Overlap.Mgf
public import Response.Overlap.Row
@[expose] public section
open Real Finset
noncomputable section
namespace Response.Overlap.Shift
variable {I : Type} [Fintype I] {x : I → ℝ} {k a d T : ℝ}

def witness (T a z : ℝ) := log (clip T (z/a))
def adjust (d t : ℝ) := exp (d*(exp (t/d)-1))

theorem identity (T d : ℝ) (ha : 0 < a) {z : ℝ} (hz : 0 ≤ z) :
    a * fee T d (z/a) = z*log z - z*log a - z*witness T a z - z +
      a*adjust d (witness T a z) := by
  have hp := positive T (z/a)
  have he : clip T (z/a)*exp (error d (witness T a z)) = adjust d (witness T a z) := by
    unfold error adjust
    rw [exp_sub,show exp (witness T a z) = clip T (z/a) from exp_log hp,mul_div_cancel₀ _ hp.ne']
  unfold fee divCost
  change a * (z/a*log (z/a/clip T (z/a)) - z/a + clip T (z/a) +
    clip T (z/a)*(exp (error d (witness T a z))-1)) = _
  rw [mul_sub (clip _ _),he,mul_one]
  rcases hz.eq_or_lt with hh|hh
  · rw [← hh]; ring
  rw [log_div (div_pos hh ha).ne' hp.ne',log_div hh.ne' ha.ne']
  unfold witness
  field_simp
  ring

theorem at_degree (h : Row k x) (hk : 0 < k) (ha : 0 < a) (t : I → ℝ) (j : ℝ) :
    log (k*a)+1 + ∑ i, (j*x i)*t i - ∑ i, a*exp (j*t i) ≤ rel k x := by
  have he (i : I) : log (k*a)*x i + (j*x i)*t i - a*exp (j*t i) + 1/k ≤
      divCost (x i) (1/k) := by
    have hh := test (h.nn i) (one_div_pos.mpr hk) (log (k*a)+j*t i)
    rw [exp_add,exp_log (by positivity),mul_sub,mul_one,← mul_assoc (1/k),
      ← mul_assoc (1/k),one_div_mul_cancel hk.ne'] at hh
    linarith
  have hh := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,h.total,
      sum_const,nsmul_eq_mul,card_univ,← h.card,mul_one_div_cancel hk.ne'] at hh
  unfold rel
  linarith
end Response.Overlap.Shift
