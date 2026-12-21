module

public import Response.Overlap.Quad
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap.Shift
variable {t T d : ℝ}
theorem exp_quad (ht : t ≤ 1/2) : exp t ≤ 1+t+2*t^2 := by
  rcases le_total t 0 with h|h
  · linarith [exp_below h,sq_nonneg t]
  apply (exp_bound_div_one_sub_of_interval h (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-t)]
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]

def error (d t : ℝ) := d*(exp (t/d)-1)-t
theorem error_le (ht : |t| ≤ T) (hT : 1 ≤ T) (hd : 8*T^2 ≤ d) :
    0 ≤ exp (error d t)-1 ∧ exp (error d t)-1 ≤ 4*t^2/d := by
  have hp : 0 < d := by nlinarith
  have hu : error d t ≤ 2*t^2/d := by
    have hs : t/d ≤ 1/2 := by rw [div_le_iff₀ hp]; nlinarith [(abs_le.mp ht).2]
    have hv := mul_le_mul_of_nonneg_left (exp_quad hs) hp.le
    have he : d*(1+t/d+2*(t/d)^2) = d+t+2*t^2/d := by field_simp
    unfold error
    linarith
  have hl : 0 ≤ error d t := by
    have hv := mul_le_mul_of_nonneg_left (add_one_le_exp (t/d)) hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne'] at hv
    unfold error
    linarith
  have hh : error d t ≤ 1/2 := by
    apply hu.trans
    rw [div_le_iff₀ hp]
    have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hs
    nlinarith
  refine ⟨sub_nonneg.mpr (one_le_exp hl),?_⟩
  rw [show 4*t^2/d = 2*(2*t^2/d) by ring]
  nlinarith [exp_quad hh]


variable {z : ℝ}
def clip (T z : ℝ) := max z (exp (-T))
def fee (T d z : ℝ) := divCost z (clip T z) +
  clip T z * (exp (error d (log (clip T z)))-1)

theorem positive (T z : ℝ) : 0 < clip T z := (exp_pos _).trans_le (le_max_right _ _)
theorem estimates (hT : 1 ≤ T) (hz : 0 ≤ z) (hu : z ≤ exp T) :
    |log (clip T z)| ≤ T ∧ divCost z (clip T z) ≤ exp (-T) := by
  have hp := positive T z
  constructor
  · rw [abs_le,Real.le_log_iff_exp_le hp,Real.log_le_iff_le_exp hp]
    exact ⟨le_max_right _ _,max_le hu (exp_le_exp.mpr (by linarith))⟩
  unfold divCost clip
  rcases le_total z (exp (-T)) with h|h
  · rw [max_eq_right h]
    rcases hz.eq_or_lt with he|he
    · simp [← he]
    have hl := log_nonpos (div_pos he (exp_pos _)).le ((div_le_one (exp_pos _)).mpr h)
    linarith [mul_nonpos_of_nonneg_of_nonpos hz hl]
  have hl := (exp_pos _).trans_le h
  rw [max_eq_left h,div_self hl.ne',log_one]
  linarith [exp_pos (-T)]

theorem fee_bound (hT : 1 ≤ T) (hd : 8*T^2 ≤ d) (hz : 0 ≤ z) (hu : z ≤ exp T) :
    fee T d z ≤ exp (-T) + (4*T^2/d)*(z+exp (-T)) := by
  obtain ⟨hl,hc⟩ := estimates hT hz hu
  have he := (error_le hl hT hd).2
  have hp : 0 < d := by nlinarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hs
  unfold fee
  apply add_le_add hc
  rw [mul_comm (clip _ _)]
  have ht : clip T z ≤ z + exp (-T) := max_le (by linarith [exp_pos (-T)]) (by linarith)
  apply mul_le_mul (he.trans ?_) ht (positive _ _).le (by positivity)
  gcongr
end Response.Overlap.Shift

