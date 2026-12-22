module

public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass
open scoped BigOperators
noncomputable section

/-- No extra long-word truncation is needed on the arithmetic corridor.
All native word lengths up to k are covered by a single paid sum. -/
theorem nonincident_forward_exponential_le
    (n p D β : ℝ) (hnp : 0≤n*p^2)
    (hD : 0<D) (hPool : n*p^2≤(11/10:ℝ)*D) (hβ : β≤16) :
    Real.exp (3*(n*p^2)*(β*timeBudget D)) ≤ (1+2*D)^27 := by
  have hNorm : 3*(n*p^2)*β≤54*D := by
    calc
      _ ≤ (3*(n*p^2))*16 := mul_le_mul_of_nonneg_left hβ (by positivity)
      _ ≤ (3*((11/10:ℝ)*D))*16 := by gcongr
      _ ≤ _ := by linarith
  have hLog : 0≤Real.log (1+2*D) := Real.log_nonneg (by linarith)
  have hTime : 0≤timeBudget D := div_nonneg hLog (by positivity)
  calc
    _ = Real.exp ((3*(n*p^2)*β)*timeBudget D) := by rw [← mul_assoc (3*(n*p^2)) β]
    _ ≤ Real.exp (54*D*timeBudget D) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hNorm hTime)
    _ = Real.exp ((27:ℝ)*Real.log (1+2*D)) := by
      unfold timeBudget
      congr 1
      field_simp
      ring
    _ = _ := by
      rw [show (27:ℝ)=((27:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,
        Real.exp_log (by positivity)]

theorem nonincident_full_depth_joint_poly
    (n p D β : ℝ) (k : ℕ)
    (hn : 1≤n) (hD : 0<D) (hPool : n*p^2≤(11/10:ℝ)*D) (hβ : β≤16)
    (hK : ((k+4:ℕ):ℝ)≤n^(1/8000:ℝ))
    (hC : 1+2*D≤n^(1/8000:ℝ)) :
    (81:ℝ)*1521*((k+4:ℕ):ℝ)^160*((k+1:ℕ):ℝ)^1520*
      (1+2*D)^1520*Real.exp (3*(n*p^2)*(β*timeBudget D)) ≤
        (81:ℝ)*1521*n^(3227/8000:ℝ) := by
  let X := n^(1/8000:ℝ)
  have hX : 0≤X := Real.rpow_nonneg (by linarith) _
  have hK' : ((k+1:ℕ):ℝ)≤X := by
    exact (by exact_mod_cast (show k+1≤k+4 by omega) :
      ((k+1:ℕ):ℝ)≤((k+4:ℕ):ℝ)).trans hK
  have hE := nonincident_forward_exponential_le n p D β (by positivity) hD hPool hβ
  calc
    _ ≤ (81:ℝ)*1521*((k+4:ℕ):ℝ)^160*((k+1:ℕ):ℝ)^1520*(1+2*D)^(1520+27) := by
      rw [pow_add,←mul_assoc _ ((1+2*D)^1520) ((1+2*D)^27)]
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ (81:ℝ)*1521*X^160*X^1520*X^(1520+27) := by
      gcongr
    _ = (81:ℝ)*1521*X^3227 := by ring
    _ = _ := by
      dsimp [X]
      rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤n)]
      norm_num

end
end JSP960.TrueFourCycle
