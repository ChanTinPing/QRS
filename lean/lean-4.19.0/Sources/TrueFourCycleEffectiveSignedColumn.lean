module

public import TrueFourCycleEffectiveSignedTail
@[expose] public section

/-! Resolve the last K ordinary steps before applying the signed
Euclidean evolution to a column. The resulting 1/sqrt(N) column norm
exactly cancels the sqrt(N) conversion back to absolute column sum. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section

variable {I : Type*} [Fintype I]

theorem vectorTwoNorm_nonneg (v : I → ℝ) : 0 ≤ vectorTwoNorm v := Real.sqrt_nonneg _

theorem vectorTwoNorm_sq (v : I → ℝ) : (vectorTwoNorm v)^2 = ∑ i, (v i)^2 := by
  unfold vectorTwoNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))

theorem vectorAbsSum_le_cardSqrt_twoNorm (v : I → ℝ) :
    (∑ i, |v i|) ≤ Real.sqrt (Fintype.card I : ℝ)*vectorTwoNorm v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ)) (fun i => |v i|)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sq_abs] at h
  have hN : (0 : ℝ) ≤ ∑ i, |v i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hR : (Real.sqrt (Fintype.card I : ℝ)*vectorTwoNorm v)^2 =
      (Fintype.card I : ℝ)*(∑ i, (v i)^2) := by
    rw [mul_pow,Real.sq_sqrt (by positivity),vectorTwoNorm_sq]
  have hn : 0 ≤ Real.sqrt (Fintype.card I : ℝ)*vectorTwoNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (vectorTwoNorm_nonneg _)
  nlinarith only [h,hR,hN,hn]

theorem vectorTwoNorm_le_cardSqrt_entry (v : I → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    vectorTwoNorm v ≤ Real.sqrt (Fintype.card I : ℝ)*C := by
  have he (i : I) : (v i)^2 ≤ C^2 := by
    rw [← sq_abs (v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
  have hE : (∑ i, (v i)^2) ≤ (Fintype.card I : ℝ)*C^2 := by
    calc
      _ ≤ ∑ _ : I, C^2 := Finset.sum_le_sum fun i _ => he i
      _ = _ := by simp [nsmul_eq_mul]
  have hR : (Real.sqrt (Fintype.card I : ℝ)*C)^2 = (Fintype.card I : ℝ)*C^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hN : 0 ≤ Real.sqrt (Fintype.card I : ℝ)*C := mul_nonneg (Real.sqrt_nonneg _) hC
  have hL := vectorTwoNorm_sq v
  have hs := vectorTwoNorm_nonneg v
  nlinarith only [hE,hR,hN,hL,hs]

theorem signed_column_bound_from_right_mixing [DecidableEq I] [Nonempty I]
    (E F : Matrix I I ℝ) {C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hF : ∀ i j, |F i j| ≤ C/(Fintype.card I : ℝ))
    (hE : ∀ v, vectorTwoNorm (E *ᵥ v) ≤ P*vectorTwoNorm v) (j : I) :
    columnAbs (E*F) j ≤ P*C := by
  let v := (Fᵀ) j
  have hR := vectorTwoNorm_le_cardSqrt_entry v
    (show 0 ≤ C/(Fintype.card I : ℝ) by positivity) (fun i => hF i j)
  have he : (E*F)ᵀ j = E *ᵥ v := by
    change (E*F).col j = E *ᵥ F.col j
    rw [← Matrix.mulVec_single_one (E*F) j,← Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
  have h₀ : (0:ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hB := vectorAbsSum_le_cardSqrt_twoNorm ((E*F)ᵀ j)
  change columnAbs (E*F) j ≤ _ at hB
  refine hB.trans ?_
  rw [he]
  calc
    _ ≤ Real.sqrt (Fintype.card I : ℝ)*(P*(Real.sqrt (Fintype.card I : ℝ)*(C/(Fintype.card I : ℝ)))) :=
      mul_le_mul_of_nonneg_left ((hE v).trans (mul_le_mul_of_nonneg_left hR hP)) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show Real.sqrt (Fintype.card I : ℝ)*(P*(Real.sqrt (Fintype.card I : ℝ)*(C/(Fintype.card I : ℝ)))) =
        (Real.sqrt (Fintype.card I : ℝ))^2*(P*C)/(Fintype.card I : ℝ) by ring,
        Real.sq_sqrt h₀.le]
      field_simp [h₀.ne']

end
end JSP960.TrueFourCycle

