module

public import SATTaggedLift
@[expose] public section

/-! Price the omitted marks at the full arm, with a quadratic correction. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.SAT
open Response.ER (UnitInterval Law poissonMass)

theorem push_sum {g : UnitInterval → ℝ} (hg : Continuous g) (N Q : Law) {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun n => poissonMass r n *
      (∫ u, g u ∂(pushScalar mult_cont N (highProductBranch Q n)).toMeasure))
      (∫ u, g u ∂(pushScalar mult_cont N (highProductPoisson r Q)).toMeasure) := by
  have h := poisson_sum r (highProductBranch Q) (readLaw_int hg N (highProductPoisson r Q))
  change HasSum (fun n => poissonMass (max r 0) n * (∫ x, readLaw g N x ∂(highProductBranch Q n).toMeasure))
    (∫ x, readLaw g N x ∂(highProductPoisson r Q).toMeasure) at h
  simp only [max_eq_left hr,readLaw_eq hg] at h
  exact h

theorem price_omitted {g : UnitInterval → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ u, ‖g u‖ ≤ M) {K : ℝ}
    (hs : ∀ x y z : UnitInterval,
      g (mult (mult x y) z) - g (mult x y) - (g (mult x z) - g x) ≤ K*(1-z.val)*(1-y.val))
    (N Q : Law) {r : ℝ} (hr : 0 ≤ r) :
    let A := pushScalar mult_cont N (highProductPoisson r Q)
    r * highBlueResponse g A Q - r^2 * (K*(1-lawMoment Q 1)^2) / 2 ≤
      (∫ x, g x ∂A.toMeasure) - (∫ x, g x ∂N.toMeasure) := by
  let A := pushScalar mult_cont N (highProductPoisson r Q)
  let B (n : ℕ) := pushScalar mult_cont N (highProductBranch Q n)
  let F (n : ℕ) := ∫ x, g x ∂(B n).toMeasure
  have hb : B 0 = N := by
    apply highLaw_moments_ext
    intro j
    simp only [B, highProduct_pushMoment, highProduct_power, pow_zero, mul_one]
  have hstep (n : ℕ) : B (n+1) = pushScalar mult_cont (B n) Q := by
    apply highLaw_moments_ext
    intro j
    simp only [B, highProduct_pushMoment, highProduct_power, pow_succ, mul_assoc]
  have hdiff (n : ℕ) : F (n+2) - 2*F (n+1) + F n ≤ K*(1-lawMoment Q 1)^2 := by
    unfold F
    rw [hstep (n+1),hstep n]
    exact readLaw_second hg hs (B n) Q
  have hswap (L : Law) : pushScalar mult_cont (pushScalar mult_cont N Q) L =
      pushScalar mult_cont (pushScalar mult_cont N L) Q := by
    apply highLaw_moments_ext
    intro j
    simp only [highProduct_pushMoment]
    ring
  have hh : HasSum (fun n => poissonMass r n * (F (n+1)-F n)) (highBlueResponse g A Q) := by
    have h := (push_sum hg (pushScalar mult_cont N Q) Q hr).sub (push_sum hg N Q hr)
    rw [highBlueResponse_is_increment hg.measurable hM]
    simp only [hswap] at h
    apply h.congr_fun
    intro n
    unfold F
    rw [hstep,mul_sub]
  have h := poisson_taylor hr hdiff (push_sum hg N Q hr) hh
  simpa only [F,hb] using h

#print axioms price_omitted
end Response.SATSign.Tagged
