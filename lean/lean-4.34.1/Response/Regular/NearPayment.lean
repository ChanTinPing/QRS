module

public import Response.Regular.NearPairs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem near_scales {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    ∃ t ρ : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < ρ ∧
      log (t*(k+1:ℝ)+1)+ρ*(log 2-log t) ≤ ε/2 := by
  let t := min 1 (ε/4/(k+1:ℝ))
  have p : 0 < t := lt_min zero_lt_one (by positivity)
  have u : t ≤ 1 := min_le_left _ _
  have b : t*((k:ℝ)+1) ≤ ε/4 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have l : log (t*(k+1:ℝ)+1) ≤ ε/4 := by
    linarith only [b,log_le_sub_one_of_pos (by positivity : 0 < t*(k+1:ℝ)+1)]
  have h : 0 < log 2-log t := sub_pos.mpr (log_lt_log p (by linarith))
  refine ⟨t,ε/4/(log 2-log t),p,u,by positivity,?_⟩
  rw [div_mul_cancel₀ _ h.ne']
  linarith only [l]

theorem near_payment {ε t ρ M s u : ℝ} {k N m b : ℕ} (p : 0 < t) (l : t ≤ 1)
    (w : log (t*(k+1:ℝ)+1)+ρ*(log 2-log t) ≤ ε/2)
    (hm : (m:ℝ) ≤ ρ*N) (hb : (b:ℝ) ≤ ρ*N)
    (pm : 0 < M) (scale : log M ≤ ε/2*N) (nu : 0 ≤ u)
    (bound : s*t^m ≤ u*(M*((t*(k+1:ℝ)+1)^N * 2^b))) :
    s ≤ u * exp (ε*N) := by
  have h := log_nonpos p.le l
  have g := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  apply le_of_mul_le_mul_right _ (pow_pos p m)
  rw [mul_assoc u]
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ nu)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul pm.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_exp]
  linarith only [scale,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_right hb g,mul_le_mul_of_nonpos_right hm h]

end Response.Regular
