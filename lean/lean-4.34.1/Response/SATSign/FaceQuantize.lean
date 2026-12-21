module

public import Response.SATSign.FaceLimbBlocks
@[expose] public section

namespace Response.SATSign

def faceCoefficientGrid (D T n : ℤ) : ℤ := (n*T)/D

theorem coefficient_grid_error {D T n : ℤ} (hD : 0<D) (hT : 0<T) :
    |(faceCoefficientGrid D T n:ℝ)/(T:ℝ)-(n:ℝ)/(D:ℝ)|≤1/(T:ℝ) := by
  have hTr : 0<(T:ℝ) := by positivity
  have hDr : 0<(D:ℝ) := by positivity
  have h1 := floor_le_div (n*T) hD
  have h2 := div_sub_one_lt_floor (n*T) hD
  unfold faceCoefficientGrid
  rw [show (((n*T/D:ℤ):ℝ)/(T:ℝ)-(n:ℝ)/(D:ℝ)) =
        ((((n*T/D:ℤ):ℝ)-((n*T:ℤ):ℝ)/(D:ℝ))/(T:ℝ)) by
          push_cast; field_simp [hTr.ne',hDr.ne']]
  rw [abs_div,abs_of_pos hTr]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith,by linarith⟩) hTr.le

theorem coefficient_grid_error_true {D T n : ℤ} {x δ : ℝ} (hD : 0<D) (hT : 0<T)
    (h : |(n:ℝ)/(D:ℝ)-x|≤δ) :
    |(faceCoefficientGrid D T n:ℝ)/(T:ℝ)-x|≤1/(T:ℝ)+δ := by
  rw [show (faceCoefficientGrid D T n:ℝ)/(T:ℝ)-x =
    ((faceCoefficientGrid D T n:ℝ)/(T:ℝ)-(n:ℝ)/(D:ℝ))+((n:ℝ)/(D:ℝ)-x) by ring]
  exact (abs_add_le _ _).trans (add_le_add (coefficient_grid_error hD hT) h)

theorem coefficient_weighted_grid_error {D T n a B : ℤ} {x δ : ℝ}
    (hD : 0<D) (hT : 0<T) (hB : 0<B) (ha : 0≤a)
    (h : |(n:ℝ)/(D:ℝ)-x|≤δ) :
    |(faceCoefficientGrid (D*B) T (n*a):ℝ)/(T:ℝ)-((a:ℝ)/B)*x|≤
      1/(T:ℝ)+((a:ℝ)/B)*δ := by
  apply coefficient_grid_error_true (mul_pos hD hB) hT
  have hDr : (D:ℝ)≠0 := by positivity
  have hBr : (B:ℝ)≠0 := by positivity
  rw [show (((n*a:ℤ):ℝ)/((D*B:ℤ):ℝ))-((a:ℝ)/B)*x =
    ((a:ℝ)/B)*((n:ℝ)/(D:ℝ)-x) by push_cast; field_simp [hDr,hBr],
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(a:ℝ)/B)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem unsignedPrefactor_37 {D n : ℤ} {x : ℝ} (hD : 0<D)
    (h : |(n:ℝ)/(D:ℝ)-x|≤1/(2:ℝ)^118) (hx : |x|≤Real.sqrt 2) :
    |(faceCoefficientGrid D ((2:ℤ)^37) n:ℝ)/(2:ℝ)^37|≤142/100 := by
  have hA := coefficient_grid_error_true hD (by norm_num : (0:ℤ)<2^37) h
  rw [Int.cast_pow,Int.cast_ofNat] at hA
  have hB : Real.sqrt (2:ℝ)≤1415/1000 :=
    (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1415/1000)).2 (by norm_num)
  have ht : |(faceCoefficientGrid D ((2:ℤ)^37) n:ℝ)/(2:ℝ)^37|≤
      |(faceCoefficientGrid D ((2:ℤ)^37) n:ℝ)/(2:ℝ)^37-x|+|x| := by
    have H := abs_add_le ((faceCoefficientGrid D ((2:ℤ)^37) n:ℝ)/(2:ℝ)^37-x) x
    rwa [sub_add_cancel] at H
  refine ht.trans ((add_le_add hA (hx.trans hB)).trans ?_)
  norm_num

theorem groupedPrefactor_37 {D n : ℤ} {x : ℝ} (hD : 0<D)
    (h : |(n:ℝ)/(D:ℝ)-x|≤1/(2:ℝ)^76) (hx : |x|≤1) :
    |(faceCoefficientGrid D ((2:ℤ)^37) n:ℝ)/(2:ℝ)^37|≤100000000001/10^11 := by
  have hA := coefficient_grid_error_true hD (by norm_num : (0:ℤ)<2^37) h
  push_cast at hA
  have ht : |(faceCoefficientGrid D ((2:ℤ)^37) n:ℝ)/(2:ℝ)^37|≤
      |(faceCoefficientGrid D ((2:ℤ)^37) n:ℝ)/(2:ℝ)^37-x|+|x| := by
    have H := abs_add_le ((faceCoefficientGrid D ((2:ℤ)^37) n:ℝ)/(2:ℝ)^37-x) x
    rwa [sub_add_cancel] at H
  norm_num at ht ⊢
  refine ht.trans ((add_le_add hA hx).trans ?_)
  norm_num

end Response.SATSign
