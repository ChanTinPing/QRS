module

public import CriticalQueryOrderedTruePop
public import CriticalQueryBoundedIidMean
@[expose] public section

/-! Signed drift to the *actual offspring query rate*. The denominator
is kept until after cancellation: comparing the two site fractions
separately loses the critical late-scale gain. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

theorem finite_calibrated_mean_exact_of_n_ne_one
    (n D i d m N pair correction forced knownError : ℝ)
    (hn : n≠1)
    (hRow : m=d-(i*(D^2/n)+pair)+correction-forced)
    (hPop : N=n-D*i-knownError) :
    let p := D/(n-1)
    m-p*N=(d-D) - p - pair + correction-forced +
      i*(p*D-D^2/n)+p*knownError := by
  dsimp only
  rw [hRow,hPop]
  have hD : D-D/(n-1)*n= -(D/(n-1)) := by
    have hn' : n-1≠0 := sub_ne_zero.mpr hn
    field_simp
    ring
  linarith

theorem exact_lifted_rate_deficit_factor
    (N k m p : ℝ) (hN : N≠0) :
    m*(k/N)-k*p=(k/N)*(m-p*N) := by
  field_simp
  ring

theorem finite_scaled_seven_square
    (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ) :
    (x₁+x₂+x₃+x₄+x₅+x₆+x₇)^2 ≤
      7*(x₁^2+x₂^2+x₃^2+x₄^2+x₅^2+x₆^2+x₇^2) := by
  let f : Fin 7→ℝ := ![x₁,x₂,x₃,x₄,x₅,x₆,x₇]
  have H := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 7)) (fun _=>(1:ℝ)) f
  norm_num [Fin.sum_univ_succ,f] at H
  simpa only [add_assoc] using H

theorem calibrated_late_query_rate_squared
    (n D i d m N B k pair correction forced knownError : ℝ)
    (hn : n≠1) (hN : 0<N) (hK : 0≤k) (hB : k/N≤B)
    (hRow : m=d-(i*(D^2/n)+pair)+correction-forced)
    (hPop : N=n-D*i-knownError) :
    let p := D/(n-1)
    (m*(k/N)-k*p)^2≤B^2*7*((d-D)^2+p^2+pair^2+correction^2+
      forced^2+(i*(p*D-D^2/n))^2+(p*knownError)^2) := by
  dsimp only
  let p := D/(n-1)
  have hB' : 0≤k/N:=div_nonneg hK hN.le
  have hp0 : 0≤B:=hB'.trans hB
  have hSq : (k/N)^2≤B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (add_nonneg hp0 hB')]
  have hE := finite_calibrated_mean_exact_of_n_ne_one n D i d m N pair correction forced knownError hn hRow hPop
  rw [exact_lifted_rate_deficit_factor _ _ _ _ hN.ne',mul_pow,hE]
  have H := finite_scaled_seven_square (d-D) (-p) (-pair) correction (-forced)
    (i*(p*D-D^2/n)) (p*knownError)
  have hH := mul_le_mul_of_nonneg_left H (sq_nonneg B)
  refine (mul_le_mul_of_nonneg_right hSq (sq_nonneg _)).trans ?_
  simp only [neg_sq] at hH
  convert hH using 1
  ring

#print axioms calibrated_late_query_rate_squared
end
end JSP960.CriticalQuery.FixedSample

