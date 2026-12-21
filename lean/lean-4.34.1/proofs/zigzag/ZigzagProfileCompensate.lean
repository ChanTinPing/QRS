module

public import ZigzagProfileRemoval
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
variable {n b k s t x j : ℕ}

theorem Removal.log_bounds (h : Removal n b k s t x j) :
    (s:ℝ) ≤ (log n-log x)*k ∧ log (n:ℝ)-log x ≤ 0.053 := by
  obtain ⟨hp,hx,hn,_,_,_⟩ := h.bounds
  have xp : 0 < (x:ℝ) := by positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := log_le_sub_one_of_pos (div_pos xp np)
  have ht := log_le_sub_one_of_pos (div_pos np xp)
  rw [log_div np.ne' xp.ne'] at ht
  rw [log_div xp.ne' np.ne'] at hs
  have ha : (x:ℝ)+s*(b:ℝ)+t*(b+1:ℝ) = n := by exact_mod_cast h.sites
  have hb : (s:ℝ)*n ≤ (n-(x:ℝ))*k := by
    have hh : (n:ℝ) ≤ b*(k:ℝ) := by linarith only [h.budget.pos,h.budget.high]
    have hl : (s:ℝ)*b ≤ n-(x:ℝ) := by linarith only [ha,show (0:ℝ) ≤ t*(b+1:ℝ) by positivity]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s),
      mul_le_mul_of_nonneg_right hl h.budget.pos.le]
  rw [le_sub_iff_add_le,le_div_iff₀ np] at hs
  constructor
  · apply le_of_mul_le_mul_right _ np
    linarith only [hb,mul_le_mul_of_nonneg_right hs h.budget.pos.le]
  linarith only [ht,(div_le_iff₀ xp).mpr hn]

theorem Removal.compensate (h : Removal n b k s t x j)
    (hg : fullGap n b k ≤ 3.56)
    (hc : (fullGap n b k - 1)*log 2 ≤ 2*core n b + 0.002) :
    removedGap b x j * log 2 ≤ 2*localCore n b x + 0.033 := by
  obtain ⟨_,_,_,hs,ht,hk⟩ := h.bounds
  have hu : (removedGap b x j + 1 - fullGap n b k) * j ≤ 3.56*s + 4.56*t := by
    rw [h.shift]
    exact add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hp := h.budget.pos
  have hf : (removedGap b x j + 1 - fullGap n b k) * k ≤
      1.053 * (3.56*s + 4.56*t) := by
    by_cases ht' : 0 ≤ removedGap b x j + 1 - fullGap n b k
    · linarith only [mul_le_mul_of_nonneg_left hk ht',hu]
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht') hp.le).trans (by positivity)
  have he := (mul_le_mul_of_nonneg_right hf base_pos.le).trans
    (mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity))
  unfold localCore
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,mul_le_mul_of_nonneg_right hc hp.le,h.log_bounds.1,hs,ht,hp]

#print axioms Removal.compensate
end Response.Zigzag.Replica.Profile
