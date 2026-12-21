module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoChordStock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical
noncomputable section

/-- The same accepted grid, with a restricted summation range (not
another experiment). The rounded 0.15 cut yields a literal
p≤2*N^(-7/20) and p*(N*p²)≤8*N^(-1/20). -/
theorem off_native_actual_lower_band_paid_density (N i : ℕ)
    (hN : 12≤N) (hi : actualCut (3/20:ℝ) N≤ i) (hEnd : i≤lowerCommonSteps N) :
    let p := residualFraction (lowerCommonM₀ N) i
    0≤p ∧ p≤2*(N:ℝ)^(-7/20:ℝ) ∧
      p*((N:ℝ)*p^2)≤8*(N:ℝ)^(-1/20:ℝ) := by
  intro p
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hM : 0<lowerCommonM₀ N := by
    unfold lowerCommonM₀
    exact_mod_cast Nat.choose_pos (by omega : 2≤N)
  have hCut : actualFraction sharedCutEta N ≤ p := by
    change residualFraction (lowerCommonM₀ N) (lowerCommonSteps N)≤
      residualFraction (lowerCommonM₀ N) i
    apply div_le_div_of_nonneg_right _ hM.le
    have hI : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hEnd
    linarith
  have hp0 : 0≤p := by
    have hc := (integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).1
    exact (Real.rpow_nonneg hN0.le _).trans (hc.trans hCut)
  have hp : p≤actualFraction (3/20:ℝ) N := by
    change residualFraction (lowerCommonM₀ N) i≤
      residualFraction (lowerCommonM₀ N) (actualCut (3/20:ℝ) N)
    apply div_le_div_of_nonneg_right _ hM.le
    have hI : (actualCut (3/20:ℝ) N:ℝ)≤ i := by exact_mod_cast hi
    linarith
  have hCorr := (integer_cut_polynomial_corridor (show (0:ℝ)≤3/20 by norm_num)
    (show (3/20:ℝ)≤1/2 by norm_num) hN).2.1
  have hB : p≤2*(N:ℝ)^(-7/20:ℝ) := by
    refine (hp.trans hCorr).trans_eq ?_
    rw [mul_div_assoc,←Real.rpow_sub hN0]
    congr 2
    norm_num
  refine ⟨hp0,hB,?_⟩
  calc
    _ = (N:ℝ)*p^3 := by ring
    _ ≤ (N:ℝ)*(2*(N:ℝ)^(-7/20:ℝ))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hB _) hN0.le
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hN0.le]
      calc
        _ = (2:ℝ)^3*((N:ℝ)^(1:ℝ)*(N:ℝ)^((-7/20:ℝ)*(3:ℕ))) := by rw [Real.rpow_one]; ring
        _ = _ := by
          rw [←Real.rpow_add hN0]
          norm_num

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
