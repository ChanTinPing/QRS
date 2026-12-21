module

public import TrueFourCycleIndependentOffNativeMinimalDisjointThickSignedBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical
noncomputable section

/-- At any genuinely reached pre-handoff index, the h≥N^.3 bound
and the real live edge mass come from its literal affine residual
fraction. No stopped probability is spent on these constraints. -/
theorem off_native_actual_thicker_band_grid (N i : ℕ)
    (hN : 12≤N) (hi : i≤actualCut (3/20:ℝ) N) :
    let p := residualFraction (lowerCommonM₀ N) i
    let h := (N:ℝ)*p^2
    let m := lowerCommonM₀ N-3*(i:ℝ)
    (N:ℝ)^(3/10:ℝ)≤h ∧ 0< m ∧ m≤(N:ℝ)^(3/2:ℝ)*h^(1/2:ℝ) := by
  intro p h m
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hMass : 0<lowerCommonM₀ N := by
    unfold lowerCommonM₀
    exact_mod_cast Nat.choose_pos (by omega : 2≤N)
  have hP : actualFraction (3/20:ℝ) N≤p := by
    change residualFraction (lowerCommonM₀ N) (actualCut (3/20:ℝ) N)≤
      residualFraction (lowerCommonM₀ N) i
    unfold residualFraction
    apply div_le_div_of_nonneg_right _ hMass.le
    have hI : (i:ℝ)≤(actualCut (3/20:ℝ) N:ℝ) := by exact_mod_cast hi
    linarith
  have hCorr := integer_cut_polynomial_corridor (show (0:ℝ)≤3/20 by norm_num)
    (show (3/20:ℝ)≤1/2 by norm_num) hN
  have hp : 0<p := (Real.rpow_pos_of_pos hN0 _).trans_le (hCorr.1.trans hP)
  have hAct : 0≤actualFraction (3/20:ℝ) N := (Real.rpow_nonneg hN0.le _).trans hCorr.1
  have hLo : (N:ℝ)^(3/10:ℝ)≤h := by
    have hc : (N:ℝ)^(3/10:ℝ)≤actualCodegreeTarget (3/20:ℝ) N := by
      rw [show (3/10:ℝ)=2*(3/20) by norm_num]
      exact hCorr.2.2.1
    exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAct hP 2) hN0.le)
  have hMulp : m=lowerCommonM₀ N*p := by unfold p m residualFraction; field_simp
  refine ⟨hLo,by rw [hMulp]; positivity,?_⟩
  have hPow : h^(1/2:ℝ)=(N:ℝ)^(1/2:ℝ)*p := by
    unfold h
    rw [Real.mul_rpow hN0.le (sq_nonneg p)]
    have hP' : (p^2)^(1/2:ℝ)=p := by
      rw [←Real.sqrt_eq_rpow, Real.sqrt_sq hp.le]
    rw [hP']
  have hSize : lowerCommonM₀ N≤(N:ℝ)^2 := by
    unfold lowerCommonM₀
    rw [Nat.cast_choose_two]
    nlinarith [sq_nonneg (N:ℝ), hN0]
  rw [hMulp,hPow,←mul_assoc,←Real.rpow_add hN0]
  rw [show (3/2:ℝ)+1/2=2 by norm_num,Real.rpow_two]
  exact mul_le_mul_of_nonneg_right hSize hp.le

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
