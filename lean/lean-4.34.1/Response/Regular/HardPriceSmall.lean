module

public import Response.Regular.RegularScales
public import Response.Regular.HardEnergy
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {k d M N V W A : ℝ}

theorem hard_price_small (s : RegularScales k d M N) (v : 0 ≤ V) (w : 0 ≤ W) (ha : 1 ≤ A) :
    256*k^0*hardPrice k d V W M (slotRate k) ((1-1/1000000)/k) (√k) N 127 64 ≤
      remainderScale A k*((1/k)*V^2 + (1/k)*V*W + (1/k)^2*W^2) := by
  have hk := s.large
  have kp : 0 < k := by linarith
  let x := root100 k
  let L := 10000*(1+((127:ℕ):ℝ))*N
  have p : 2 ≤ x := s.size
  have a : 1 ≤ x := by linarith
  have u := pow_le_pow_right₀ a (show 6 ≤ 24 by decide)
  have f : 2*x^6 ≤ A*x^25 := by
    have e := mul_le_mul p u (by positivity) (by positivity)
    exact (e.trans_eq (by ring : x*x^24 = x^25)).trans (le_mul_of_one_le_left (by positivity) ha)
  have g : x^8+1 ≤ A*x^25 := by
    have h := mul_le_mul p (pow_le_pow_right₀ a (show 8 ≤ 24 by decide))
      (by positivity) (by positivity)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) ha)
    linarith only [h,one_le_pow₀ a (n:=8)]
  have n := s.low
  have h := mul_le_mul_of_nonneg_right s.multiplier
    (show 0 ≤ 2*slotRate k*V*W+(slotRate k)^2*W^2 by positivity)
  have l : 256*k^0*(exp 2*d^2*(2*slotRate k*(L*V*W)+(slotRate k)^2*(L*W^2))) ≤
      2*x^6*(1/k*V*W) + x^8*((1/k)^2*W^2) := by
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · unfold L; ring
    · unfold slotRate x; ring
  have q := add_le_add l (s.tail W 0 (by decide))
  unfold hardPrice
  dsimp only
  rw [mul_add,root100_scale]
  refine q.trans ?_
  have i := mul_le_mul_of_nonneg_right f (show 0 ≤ 1/k*V*W by positivity)
  have j := mul_le_mul_of_nonneg_right g (show 0 ≤ (1/k)^2*W^2 by positivity)
  have z : 0 ≤ A*x^25*(1/k*V^2) := by positivity
  change _ ≤ A*x^25*_
  linarith only [i,j,z]

end Response.Regular
