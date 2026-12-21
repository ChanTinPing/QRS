module

public import ZigzagTransToggle
public import ZigzagMarkCubic
@[expose] public section

/-! Linear cost of one tilt update from lower and upper estimates
for the list of labels that use that coordinate. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

def bias (t : ℝ) := (1-exp (-t))/(1+exp (-t))

theorem bias_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ bias t ∧ bias t ≤ t ∧ |bias t - t/2| ≤ t^2 := by
  have h := add_one_le_exp (-t)
  have hl := add_one_le_exp t
  have hz : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have prod : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have hp : 0 < 1+exp (-t) := by positivity
  have up : bias t ≤ t := (div_le_iff₀ hp).mpr (by nlinarith only [h,mul_nonneg ht (exp_pos (-t)).le])
  refine ⟨div_nonneg (by linarith) hp.le,up,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [neg_le_sub_iff_le_add,← sub_le_iff_le_add,bias,le_div_iff₀ hp]
    have e := mul_le_mul_of_nonneg_right hl (exp_pos (-t)).le
    nlinarith only [e,prod,mul_le_mul_of_nonneg_left h ht,sq_nonneg t,
      mul_nonneg (sq_nonneg t) (exp_pos (-t)).le]
  rw [sub_le_iff_le_add,bias,div_le_iff₀ hp]
  nlinarith only [h,mul_le_mul_of_nonneg_left h ht,sq_nonneg t,
      mul_nonneg (sq_nonneg t) (exp_pos (-t)).le]

theorem single_log {t a κ d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hh : |a-κ| ≤ d) (hk : 0 ≤ κ) :
    |log (1+bias t*a)-t*κ/2| ≤ t*(3*d+2*t*κ) := by
  obtain ⟨nn,ub,ab⟩ := bias_bounds ht
  have hs : 1 ≤ 1+bias t*a := le_add_of_nonneg_right (mul_nonneg nn ha)
  have hx : (bias t*a)^2 ≤ t^2*a := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ nn ub 2) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
  have h := log_near_one hs
  rw [add_sub_cancel_left] at h
  calc
    _ ≤ |log (1+bias t*a)-bias t*a| + |bias t*(a-κ)| + |(bias t-t/2)*κ| := by
      rw [show log (1+bias t*a)-t*κ/2 =
        ((log (1+bias t*a)-bias t*a)+bias t*(a-κ))+(bias t-t/2)*κ by ring]
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ t^2*a + t*d + t^2*κ := by
      rw [abs_mul,abs_mul,abs_of_nonneg nn,abs_of_nonneg hk]
      exact add_le_add (add_le_add (h.trans hx) (mul_le_mul ub hh (abs_nonneg _) ht))
        (mul_le_mul_of_nonneg_right ab hk)
    _ ≤ _ := by
      have hd := (abs_nonneg _).trans hh
      have le := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) ht
      nlinarith only [mul_le_mul_of_nonneg_left le ht,
        mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) hd,mul_nonneg ht hd]

theorem response_bound {d D κ δ ε : ℝ} (pos : 0 < d) (half : D / 2 ≤ d) (mn : d ≤ D)
    (hn : 0 ≤ κ) (small : κ ≤ 1/2) (hd : 0 ≤ δ) (he : 0 ≤ ε) (up : d ≤ D * exp (δ-κ)) (lo : D*(1-(κ+ε)) ≤ d) :
    |(D/d-1)-κ| ≤ δ + 2*κ^2 + 3*ε := by
  have dpos := pos.trans_le mn
  have e : exp (κ-δ) ≤ D/d := by
    rw [le_div_iff₀ pos,mul_comm,← le_div_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,neg_sub]
    exact up
  have lb := (add_one_le_exp _).trans e
  have upper : D/d ≤ 2 := (div_le_iff₀ pos).mpr (by linarith)
  have lo' : D/d*(1-(κ+ε)) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pos,one_mul]
    exact lo
  have hp := mul_le_mul_of_nonneg_right upper he
  have hu : D/d-1 ≤ 2*κ+2*ε := by
    linarith only [lo',hp,mul_le_mul_of_nonneg_right upper hn]
  apply abs_le.mpr
  constructor
  · linarith only [lb,sq_nonneg κ,he]
  linarith only [lo',hp,mul_le_mul_of_nonneg_right hu hn,
    mul_le_mul_of_nonneg_right small he,hd]
#print axioms response_bound

end Response.Zigzag.Replica.FibreRepair.Transition
end
