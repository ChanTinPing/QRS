module

public import TrueFourCycleFreshShortBackwardsTaggedCounting
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter NormedSpace
open scoped BigOperators
noncomputable section

theorem off_fresh_short_positive_exp_partial (x : ℝ) (hx : 0≤x) (L : ℕ) :
    (∑ k∈Finset.range L, x^k/(k.factorial:ℝ))≤Real.exp x := by
  have hSum := expSeries_div_hasSum_exp (𝕂:=ℝ) x
  rw [←Real.exp_eq_exp_ℝ] at hSum
  rw [←hSum.tsum_eq]
  exact hSum.summable.sum_le_tsum _ (fun k _=>div_nonneg (pow_nonneg hx _) (by positivity))

/-- One charged forbidden birth in any position costs one width,
not one width per step under the normalized time integral. -/
theorem off_fresh_short_tagged_exp_partial (x : ℝ) (hx : 0≤x) (L : ℕ) :
    (∑ k∈Finset.range (L+1),(k:ℝ)*x^k/(k.factorial:ℝ))≤x*Real.exp x := by
  rw [Finset.sum_range_succ']
  have hEq (k : ℕ) : ((k+1:ℕ):ℝ)*x^(k+1)/((k+1).factorial:ℝ) =
      x*(x^k/(k.factorial:ℝ)) := by
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have hP : (0:ℝ)<(k.factorial:ℝ) := by positivity
    have hQ : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
    field_simp [hP.ne',hQ.ne']; ring
  simp only [Nat.cast_zero,zero_mul,zero_div,add_zero,hEq,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (off_fresh_short_positive_exp_partial x hx L) hx

/-- Convert the true moving row allowance to an absolute one-pass
factor. The long bulk still goes through the *signed* semigroup. -/
theorem off_fresh_short_marked_row_absolute_envelope
    {S s δ : ℝ} (hs : 0≤s ∧ s≤S) (hδ : 0≤δ)
    (hSmall : 2*δ*S≤1) (K : ℕ) :
    (∑ k∈Finset.range (K+1),
      (k:ℝ)*(2*(1+δ)*s)^k/(k.factorial:ℝ))≤
      (2*(1+δ)*s)*Real.exp 1*Real.exp (2*s) := by
  have hP : 0≤2*(1+δ)*s := mul_nonneg (by positivity) hs.1
  refine (off_fresh_short_tagged_exp_partial _ hP K).trans ?_
  have hh : 2*δ*s≤1 := (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans hSmall
  have he : Real.exp (2*(1+δ)*s)≤Real.exp 1*Real.exp (2*s) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hh]
  rw [mul_assoc _ (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left he hP

end
end JSP960.TrueFourCycle
