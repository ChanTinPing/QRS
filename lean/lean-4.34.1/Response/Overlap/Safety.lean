module

public import Response.Overlap.FeeAll
public import Response.Overlap.WindowCost
@[expose] public section
open Real
noncomputable section
namespace Response.Overlap.Shift
variable {k d δ L : ℝ}
theorem huge (h : 128 ≤ L) : 10000000*L^3 ≤ exp L := by
  have hl : 0 < L := by linarith
  have he : L ≤ exp (L/8) := by
    apply le_trans _ (quadratic_le_exp_of_nonneg (by positivity))
    nlinarith
  have hu : 10000000 ≤ L^5 := le_trans (by norm_num : (10000000:ℝ) ≤ 128^5)
    (pow_le_pow_left₀ (by norm_num) h _)
  have hh := pow_le_pow_left₀ hl.le he 8
  rw [← Real.exp_natCast_mul,show ((8:ℕ):ℝ)*(L/8) = L by push_cast; ring] at hh
  apply le_trans _ hh
  rw [show L^8 = L^5*L^3 by ring]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem setup (H : Window k d) (hδ : 0 < δ) (hu : δ ≤ 0.001) (hb : 512 ≤ δ^2*log k) :
    Safe (4*log k) k d (δ/8) := by
  have hp : 0 < k := by linarith [H.size]
  have hm : 0 < k-1 := by linarith [H.size]
  have hL : 128 ≤ log k := H.large.trans (log_le_log hm (by linarith))
  have hl : 0 < log k := by linarith
  have he : 10000000*(log k)^3 ≤ k := by simpa only [exp_log hp] using huge hL
  have hk : k ≤ d := by
    have hi := (le_div_iff₀ hm).mp H.low
    linarith [mul_le_mul_of_nonneg_right H.large hm.le,H.size]
  have hd := hp.trans_le hk
  have hs : 8*(4*log k)^2 ≤ d := by
    linarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (log k)),sq_nonneg (log k)]
  have hi : exp (-(4*log k)) = (k^4)⁻¹ := by
    rw [exp_neg,show 4*log k = ((4:ℕ):ℝ)*log k by norm_num,exp_natCast_mul,exp_log hp]
  have hh : 8*exp (-(4*log k)) ≤ 0.0001/log k := by
    rw [hi,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hl]
    have hk4 : k ≤ k^4 := le_self_pow₀ (by linarith [H.size]) (by decide)
    have hh : log k ≤ log k ^ 3 := le_self_pow₀ (by linarith) (by decide)
    linarith
  have hq : 64*(4*log k)^2/d ≤ 0.0002/log k := by
    rw [div_le_div_iff₀ hd hl]
    linarith [show 0 < log k ^ 3 by positivity]
  have hr : rate (4*log k) d ≤ 0.0003/log k := by
    unfold rate
    rw [show (0.0003:ℝ) = 0.0001+0.0002 by norm_num,add_div]
    exact add_le_add hh hq
  refine ⟨H.size,(exp_log hp).ge.trans (exp_le_exp.mpr (by linarith)),by linarith,hs,
    hr.trans ((div_le_iff₀ hl).mpr ?_),hr.trans ((div_le_iff₀ hl).mpr (by linarith)),?_⟩
  · linarith [mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hl.le]
  rw [hi,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hm]
  have ha : 1000 ≤ k^2 := by nlinarith [H.size]
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg k),sq_nonneg k]
end Response.Overlap.Shift
