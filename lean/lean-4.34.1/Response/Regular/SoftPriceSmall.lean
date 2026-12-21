module

public import Response.Regular.RegularScales
public import Response.Regular.RegularEnergy
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {k d M N V W A : ℝ}

theorem soft_price_small (s : RegularScales k d M N) (v : 0 ≤ V) (w : 0 ≤ W)
    (ha : 1 ≤ A) {j : ℕ} (hj : j ≤ 4) :
    256*k^j*regularPrice k d V W M (slotRate k) ((1-1/1000000)/k) (√k) N 127 64 j ≤
      remainderScale A k*((1+1/k)*V^2 + (1/k)*V*W + (1/k)^2*W^2) := by
  have hk := s.large
  have kp : 0 < k := by linarith
  let x := root100 k
  let L := 10000*(1+((127:ℕ):ℝ))*N
  let z := slotRate k
  have p : 2 ≤ x := s.size
  have a : 1 ≤ x := by linarith
  have m := s.nn
  have zp : 0 ≤ z := s.low
  have zh : z ≤ 1 := s.high
  have f : x^12 ≤ A*x^25 := (pow_le_pow_right₀ a (show 12 ≤ 25 by decide)).trans
    (le_mul_of_one_le_left (by positivity) ha)
  have g : x^16+1 ≤ A*x^25 := by
    have h := mul_le_mul p (pow_le_pow_right₀ a (show 16 ≤ 24 by decide))
      (by positivity) (by positivity)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) ha)
    linarith only [h,one_le_pow₀ a (n:=16)]
  have b : ((8+2*((127:ℕ):ℝ))*N*V^2 + z^2*(2*(2^2*((8+2*((127:ℕ):ℝ))*N*V^2) +
      (32+4608*((127:ℕ):ℝ))*N*W^2))) ≤ L*(V^2+z^2*W^2) := by
    have e := mul_le_of_le_one_left (show 0 ≤ N*V^2 by positivity) (pow_le_one₀ zp zh (n:=2))
    unfold L
    push_cast
    linarith only [e,show 0 ≤ N*V^2 by positivity,show 0 ≤ z^2*N*W^2 by positivity]
  have r : k^j*z^j ≤ x^8 := by
    rw [← mul_pow,show k*z=x^2 by unfold z slotRate x; field_simp,← pow_mul]
    exact pow_le_pow_right₀ a (by omega)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul s.multiplier r
    (by positivity : 0 ≤ k^j*z^j) (by positivity)) (show 0 ≤ V^2+z^2*W^2 by positivity)
  unfold regularPrice
  rw [mul_add,root100_scale]
  refine le_trans (add_le_add (show _ ≤ x^12*V^2+x^16*((1/k)^2*W^2) from ?_) (s.tail W j hj)) ?_
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
      (by positivity : 0 ≤ exp 2*d^2*z^j)) (by positivity : 0 ≤ 256*k^j)).trans ?_
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · unfold L; ring
    · unfold z slotRate x; ring
  · have i := mul_le_mul_of_nonneg_right f (sq_nonneg V)
    have l := mul_le_mul_of_nonneg_right g (show 0 ≤ (1/k)^2*W^2 by positivity)
    have z' : 0 ≤ A*x^25*((1/k)*V^2 + 1/k*V*W) := by positivity
    change _ ≤ A*x^25*_
    linarith only [i,l,z']

end Response.Regular
