module

public import Response.Regular.DiscountRate
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def root100 (k : ℝ) := exp (log k*(1/100))
def slotRate (k : ℝ) := root100 k ^ 2 / k

theorem root100_grows : Tendsto (fun k : ℕ => root100 k) atTop atTop :=
  tendsto_exp_atTop.comp ((log_grows (show Tendsto (fun i : ℕ => i) atTop atTop
    from tendsto_id)).atTop_mul_const (by norm_num : (0:ℝ) < 1/100))

theorem root100_pow {k : ℝ} (hk : 0 < k) : (root100 k)^100 = k := by
  unfold root100
  rw [← exp_natCast_mul,show ((100:ℕ):ℝ)*(log k*(1/100)) = log k by norm_num; ring,exp_log hk]

theorem root100_scale (A k : ℝ) :
    remainderScale A k = A*(root100 k)^25 := by
  unfold root100 remainderScale
  rw [← exp_natCast_mul,show ((25:ℕ):ℝ)*(log k*(1/100)) = log k/4 by norm_num; ring]

theorem slotRate_range {k : ℝ} (hk : 0 < k) (hx : 1 ≤ root100 k) :
    0 ≤ slotRate k ∧ slotRate k ≤ 1 := by
  unfold slotRate
  refine ⟨by positivity,(div_le_one hk).mpr ?_⟩
  exact (pow_le_pow_right₀ hx (by decide : 2 ≤ 100)).trans_eq (root100_pow hk)

theorem regular_decay {k d M : ℝ} (hk : 0 < k) (hl : 0 ≤ log k)
    (hm : 1 ≤ M) (cap : 1+2*M*exp 1 ≤ root100 k)
    (hd : 1999/1000*k*log k ≤ d) :
    let b := (1-1/1000000)/k
    let h := (1/10^9)/k
    2*M*exp 1 * exp (-d*(b-((127:ℕ):ℝ)/4*h)) ≤ 1/k*slotRate k ∧
    k*(√k*(1+2*M*exp 1)^2*exp (-d*b)) ≤ 1 := by
  intro b h
  have p : 0 < M := by linarith
  have nb : 0 ≤ b := div_nonneg (by norm_num) hk.le
  have lb := mul_le_mul_of_nonneg_right hd nb
  rw [show 1999/1000*k*log k*b = (1999/1000)*(1-1/1000000)*log k
    by unfold b; field_simp] at lb
  have s : 0 ≤ b-((127:ℕ):ℝ)/4*h := by
    unfold b h
    field_simp
    norm_num
  have u := mul_le_mul_of_nonneg_right hd s
  rw [show 1999/1000*k*log k*(b-((127:ℕ):ℝ)/4*h) =
      (1999/1000)*(1-1/1000000-127/4*(1/10^9))*log k by
        unfold b h; push_cast; field_simp] at u
  constructor
  · refine (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans cap) (exp_pos _).le).trans ?_
    rw [slotRate,root100,show 1/k*(exp (log k*(1/100))^2/k) =
      exp (log k*(1/100))^2/exp (log k)^2 by rw [exp_log hk]; ring]
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_sub,← exp_add,exp_le_exp]
    push_cast
    linarith only [hl,u]
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap 2) (sqrt_nonneg _))
      (exp_pos _).le) hk.le).trans ?_
    conv_lhs => lhs; rw [← exp_log hk]
    rw [exp_sqrt hk,root100,← exp_natCast_mul,← exp_add,← exp_add,← exp_add,exp_le_one_iff]
    push_cast
    linarith only [hl,lb]

end Response.Regular
