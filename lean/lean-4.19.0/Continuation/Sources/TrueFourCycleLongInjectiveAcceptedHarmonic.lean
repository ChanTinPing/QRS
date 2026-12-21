module

public import TrueFourCycleLongInjectiveSharpStripe
public import BookPrivateCavityBFLForwardNoiseFinal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators
noncomputable section

/-- Reciprocal square-root codegree densities are an exact constant
times reciprocal accepted edge masses. No approximation of the
last small number of accepted steps is required. -/
theorem longInjective_accepted_harmonic (N : ℕ) (hN : 12≤N) :
    (∑ i∈range (lowerCommonSteps N),1/Real.sqrt (sharedBFLD N i)) ≤
      (N:ℝ)^(3/2:ℝ)*Real.log (N:ℝ) := by
  let n := (N:ℝ)
  let L := lowerCommonSteps N
  let m₀ := (N.choose 2:ℝ)
  let m (i : ℕ) := m₀-3*(i:ℝ)
  have hn₀ : 0<n := by unfold n; exact_mod_cast (show 0<N by omega)
  have hn₁ : 1≤n := by unfold n; exact_mod_cast (show 1≤N by omega)
  have hm₀ : 0<m₀ := by unfold m₀; exact_mod_cast (Nat.choose_pos (show 2≤N by omega))
  have H := integer_cut_log_and_edges (eta:=sharedCutEta)
    (by norm_num [sharedCutEta]) (by norm_num [sharedCutEta]) hN
  change n^((1:ℝ)/2)≤m L ∧ _ at H
  have hm : 0<m L := (Real.rpow_pos_of_pos hn₀ _).trans_le H.1
  have hLog := H.2.2
  change Real.log m₀-Real.log (m L)≤(1:ℝ)/2*Real.log n at hLog
  have hMass (i : ℕ) (hi : i≤L) : 0<m i := by
    have hic : (i:ℝ)≤L := by exact_mod_cast hi
    change 0<m₀-3*(i:ℝ)
    dsimp only [m] at hm
    linarith
  have hD (i : ℕ) (hi : i≤L) :
      1/Real.sqrt (sharedBFLD N i) = (m₀/Real.sqrt n)*(1/m i) := by
    have hp : 0<m i/m₀ := div_pos (hMass i hi) hm₀
    change 1/Real.sqrt (n*(m i/m₀)^2)=(m₀/Real.sqrt n)*(1/m i)
    rw [Real.sqrt_mul hn₀.le,Real.sqrt_sq_eq_abs,abs_of_pos hp]
    field_simp [(Real.sqrt_pos.2 hn₀).ne', (hMass i hi).ne',hm₀.ne']
  have hM : m₀≤n^2 := by unfold n m₀; exact_mod_cast (Nat.choose_le_pow N 2)
  have hScalar : m₀/Real.sqrt n≤n^(3/2:ℝ) := by
    calc
      _ ≤ n^2/Real.sqrt n := div_le_div_of_nonneg_right hM (Real.sqrt_nonneg _)
      _ = n^(3/2:ℝ) := by
        rw [Real.sqrt_eq_rpow,←Real.rpow_natCast n 2,←Real.rpow_sub hn₀]
        norm_num
  have hHarmonic := bflNoise_harmonic_mass m₀ L hm
  have hHarmonic' : (∑ i∈range L,1/m i)≤Real.log n := by
    change (∑ i∈range L,1/m i)≤(Real.log m₀-Real.log (m L))/3 at hHarmonic
    have hℓ := Real.log_nonneg hn₁
    linarith only [hHarmonic,hLog,hℓ]
  calc
    _ = ∑ i∈range L,(m₀/Real.sqrt n)*(1/m i) :=
      sum_congr rfl (fun i hi=>hD i (mem_range.mp hi).le)
    _ = (m₀/Real.sqrt n)*(∑ i∈range L,1/m i) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul hScalar hHarmonic'
      (sum_nonneg (fun i hi=>one_div_nonneg.mpr (hMass i (mem_range.mp hi).le).le))
      (Real.rpow_nonneg hn₀.le _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
