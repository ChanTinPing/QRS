module

public import ZigzagProfileCosts
public import ZigzagProfileTypical
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue
variable {n b k m : ℕ} {G : Graph n} {q : ℕ × ℕ} {a w : ℝ}

theorem Costs.accurate (h : Costs n b a w)
    (hg : |fullGap n b k - Root.gapLimit a| ≤ 0.001) :
    (fullGap n b k - 1)*log 2 ≤ 2*core n b + 0.002 := by
  have he := mul_le_mul_of_nonneg_right (abs_le.mp hg).2 base_pos.le
  unfold Root.gapLimit at he
  have ht := (abs_lt.mp h.near).1
  linarith only [he,ht,div_mul_cancel₀ (2:ℝ) base_pos.ne',log_two_lt_d9]

theorem prepare_lower (hc : Costs n b a w) (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hm : 10000*m*(b+1) ≤ n) (hk : narrow n b k) (hw : LargeType G b m k w q)
    (ht : ¬tooMany b G) (hg : |fullGap n b k - Root.gapLimit a| ≤ 0.001) :
    Prepared G b m k q w false := by
  have h := dimensions (by have ht := Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_right m (show 20 ≤ 10000 by decide)); exact ht.trans hm :
    20*m*(b+1) ≤ n) hk hw.1
  have hd := removal hm hk hw.1 h
  have hb : (50:ℝ) ≤ b := by exact_mod_cast h.big
  have hn : k ≤ n := by exact_mod_cast (show (k:ℝ) ≤ n by nlinarith only [hb,hk.1.low,hk.1.pos])
  have hj : colors k q ≤ k := by have := h.fit;omega
  obtain ⟨_,hx,hx',_⟩ := hd.bounds
  have hu : n ≤ 2*sites n b q := by
    exact_mod_cast (show (n:ℝ) ≤ 2*sites n b q by
      linarith only [hx',Nat.cast_nonneg (α:=ℝ) (sites n b q)])
  have hw' : 0 ≤ w := by linarith only [hc.loss,show (0:ℝ) ≤ 10*(b:ℝ)^3 by positivity]
  refine prepare h hw (hc.many _ h.many) (not_lt.mp ht) hd
    (hc.penalty h.big hn hj h.positive) hw' (hc.scale _ hu hx) ?_ hc.pow
    (hc.enough h.big h.many)
  apply hd.lower_params _ _ _ (hc.accurate hg)
  · have h1 : 2.88 ≤ 2 / log 2 := (le_div_iff₀ base_pos).mpr (by linarith [log_two_lt_d9])
    unfold Root.gapLimit at hg
    linarith only [h1,ha',(abs_le.mp hg).1]
  · have h1 : 2 / log 2 ≤ 2.887 := (div_le_iff₀ base_pos).mpr (by linarith [log_two_gt_d9])
    unfold Root.gapLimit at hg
    linarith only [h1,ha,(abs_le.mp hg).2]
  linarith only [(abs_lt.mp hc.near).2,mul_le_mul_of_nonneg_right ha base_pos.le,log_two_gt_d9]

#print axioms prepare_lower
end Response.Zigzag.Replica.Profile
