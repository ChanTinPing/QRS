module

public import ZigzagProfileCompensate
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open FibreRepair.Witness
variable {n b k s t x j : ℕ} {D : ℝ} {upper : Bool}

structure Parameters (n b x : ℕ) (D : ℝ) (upper : Bool) : Prop where
  low : 1.53 ≤ D
  high : D ≤ 2.59
  extra : upper = true → 1.86 ≤ D
  price : localCore n b x + 0.001 ≤ capSlope upper
  track : D * log 2 ≤ 2*localCore n b x + 0.033

theorem Removal.shift_bounds (h : Removal n b k s t x j)
    (hl : 2 ≤ fullGap n b k) (hu : fullGap n b k ≤ 3.56) :
    fullGap n b k - 1 ≤ removedGap b x j ∧
    (removedGap b x j + 1 - fullGap n b k) * j ≤ 3.56*s + 4.56*t := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast h.live
  constructor
  · have ht := h.shift
    have hz : 0 ≤ fullGap n b k := by linarith
    have he : 0 ≤ (removedGap b x j + 1 - fullGap n b k) * j := by rw [ht]; positivity
    linarith [nonneg_of_mul_nonneg_left he hp]
  rw [h.shift]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem Removal.lower_params (h : Removal n b k s t x j)
    (hl : 2.54 ≤ fullGap n b k) (hu : fullGap n b k ≤ 2.89)
    (hp : core n b ≤ 0.655)
    (hc : (fullGap n b k - 1)*log 2 ≤ 2*core n b + 0.002) :
    Parameters n b x (removedGap b x j) false := by
  obtain ⟨_,_,_,hs,ht,hk⟩ := h.bounds
  obtain ⟨he,hf⟩ := h.shift_bounds (by linarith) (by linarith)
  refine ⟨by linarith,?_,by simp,?_,h.compensate (by linarith) hc⟩
  · have hj : 0 < (j:ℝ) := by exact_mod_cast h.live
    apply le_of_mul_le_mul_right _ hj
    linarith only [hs,ht,hk,hf,hj,mul_le_mul_of_nonneg_right hu hj.le]
  · change core n b + (log n - log x) + 0.001 ≤ 0.71
    linarith only [hp,h.log_bounds.2]

theorem Removal.upper_params (h : Removal n b k s t x j)
    (hl : 2.86 ≤ fullGap n b k) (hu : fullGap n b k ≤ 3.56)
    (hp : core n b ≤ 0.886) (hs : 1000*s*b ≤ n)
    (hc : (fullGap n b k - 1)*log 2 ≤ 2*core n b + 0.002) :
    Parameters n b x (removedGap b x j) true := by
  obtain ⟨hx,_,_,_,ht,hk⟩ := h.bounds
  obtain ⟨he,hf⟩ := h.shift_bounds (by linarith) hu
  refine ⟨by linarith,?_,by intro;linarith,?_,h.compensate hu hc⟩
  · have hj : 0 < (j:ℝ) := by exact_mod_cast h.live
    have hb := h.budget.size
    have hs' : (s:ℝ) ≤ 0.001*k := by
      apply le_of_mul_le_mul_right _ (show 0 < (b:ℝ) by positivity)
      linarith only [h.budget.high,h.budget.pos,show 1000*(s:ℝ)*b ≤ n by exact_mod_cast hs]
    apply le_of_mul_le_mul_right _ hj
    linarith only [hs',ht,hk,hf,hj,mul_le_mul_of_nonneg_right hu hj.le]
  have hn : (0:ℝ) < n := by exact_mod_cast hx.trans_le h.bounds.2.1
  have he' : (x:ℝ)+s*(b:ℝ)+t*(b+1:ℝ) = n := by exact_mod_cast h.sites
  have hr : (n:ℝ) ≤ 1.003*x := by
    linarith only [he',hn,show 1000*(s:ℝ)*b ≤ n by exact_mod_cast hs,
      show 10000*(t:ℝ)*(b+1:ℝ) ≤ n by exact_mod_cast h.two]
  have ht' := log_le_sub_one_of_pos (div_pos hn (show (0:ℝ)<x by positivity))
  rw [log_div hn.ne' (by positivity)] at ht'
  change core n b + (log n - log x) + 0.001 ≤ 0.89
  linarith only [hp,ht',(div_le_iff₀ (by positivity : (0:ℝ)<x)).mpr hr]

#print axioms Removal.lower_params
#print axioms Removal.upper_params
end Response.Zigzag.Replica.Profile
