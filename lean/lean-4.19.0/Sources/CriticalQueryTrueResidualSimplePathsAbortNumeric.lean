module

public import TerminalDegreeForkNumeric
public import CriticalQueryTrueResidualSimplePathsLongSuffix
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.AnnealedBudget
open scoped Classical
noncomputable section

/-- After dividing the real P3 short defect roster by its actual
seed count, the per-visit timing can be summed by the existing
factorial budget. This does not absorb the long suffix input. -/
theorem path_first_extra_factorial_budget
    (A B C : Finset ℕ) (n s₀ : ℕ) {p D σ nSeed K : ℝ}
    (hn : 0<(n:ℝ)) (hp : 0<p) (hD : 1≤D) (hScale : D=(n:ℝ)*p^2)
    (hDen : (n:ℝ)^2*p^3/2≤nSeed) (hK : 0≤K)
    (F : ℕ→ℕ→ℕ→ℝ)
    (hS : ∀ a∈A,∀ b∈B,∀ c∈C,a+b+c<s₀ →
      F a b c≤K*(n:ℝ)^σ*((n:ℝ)^2*p^3)*D^(a+b+c)*p/nSeed*
        ((scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c))
    (hL : ∀ a∈A,∀ b∈B,∀ c∈C,s₀≤a+b+c →
      F a b c≤K*(n:ℝ)^σ*(4*D)^(a+b+c-s₀)*
        ((scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c)) :
    (∑ a∈A,∑ b∈B,∑ c∈C,F a b c)≤
      2*K*(n:ℝ)^σ*(2*p+(D^s₀)⁻¹)*(scale D)^15 := by
  have hnp : 0<(n:ℝ)*p := mul_pos hn hp
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hnSeed : 0<nSeed := (show 0<(n:ℝ)^2*p^3/2 by positivity).trans_le hDen
  have hP : (n:ℝ)^2*p^3/nSeed≤2 := by
    exact (div_le_iff₀ hnSeed).2 (by linarith only [hDen])
  apply degree_first_extra_factorial_budget A B C n s₀ hn hp hD hScale
    (show (n:ℝ)*p/2≤(n:ℝ)*p by linarith) (show 0≤2*K by positivity) F
  · intro a ha b hb c hc hLt
    refine (hS a ha b hb c hc hLt).trans ?_
    let W := (scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c
    have hW : 0≤W := by
      unfold W coeff scale
      have hT := timeBudget_nonneg hD0
      positivity
    have hM := mul_le_mul_of_nonneg_right hP
      (show 0≤K*(n:ℝ)^σ*D^(a+b+c)*p*W by positivity)
    have hEq : D^(a+b+c+1)/((n:ℝ)*p)=D^(a+b+c)*p := by
      rw [pow_succ]
      rw [hScale]
      field_simp
      ring
    calc
      _ = (((n:ℝ)^2*p^3)/nSeed)*(K*(n:ℝ)^σ*D^(a+b+c)*p*W) := by unfold W; ring
      _≤_ := hM
      _ = _ := by
        rw [show 2*K*(n:ℝ)^σ*D^(a+b+c+1)/((n:ℝ)*p)=
          2*K*(n:ℝ)^σ*(D^(a+b+c+1)/((n:ℝ)*p)) by ring,hEq]
        unfold W
        ring
  · intro a ha b hb c hc hGe
    have h := hL a ha b hb c hc hGe
    refine h.trans ?_
    have hT := timeBudget_nonneg hD0
    have hW : 0≤(scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c := by
      unfold coeff scale
      positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show K ≤ 2*K by linarith only [hK]) (Real.rpow_nonneg hn.le _)
        |> fun hh=>mul_le_mul_of_nonneg_right hh (by positivity)) hW

end
end JSP960.TerminalDegreeAdaptive

