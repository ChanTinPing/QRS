module

public import BookPrivateCavitySameMReservoirCumulants
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Metric
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

theorem logActivity_logDerivative_norm
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E) (a0 w : ℂ)
    (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C) (hsmall : a*(1+(Δ:ℝ))≤1/16)
    (hw : ‖a0*Complex.exp w‖≤a) :
    ‖logDerivative (logActivityPartition L A C a0) w‖≤2*(L.card:ℝ)*a := by
  unfold logDerivative
  rw [logActivityDerivative_pin_sum,Finset.sum_div]
  apply (norm_sum_le _ _).trans
  have hs := (reservoir_complex_zero_free Δ L A C (fun _ => a0*Complex.exp w) a ha hA hsmall
      (fun _ => hw)).2
  calc
    _ ≤ ∑ _∈L,2*a := Finset.sum_le_sum hs
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

theorem logActivity_logDerivative_third_bound
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E) (a0 c : ℂ)
    (a r : ℝ) (ha : 0≤a) (hr : 0<r) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/16) (hdisc : ∀ w∈closedBall c (2*r),‖a0*Complex.exp w‖≤a) :
    ‖deriv (deriv (logDerivative (logActivityPartition L A C a0))) c‖≤2*(L.card:ℝ)*a/r^2 := by
  let Z := logActivityPartition L A C a0
  have hZ := differentiable_logActivityPartition L A C a0
  let U := {w : ℂ | Z w≠0}
  have hO : IsOpen U := isOpen_ne_fun hZ.continuous continuous_const
  have hU : closedBall c (2*r)⊆U := fun w hw =>
    (reservoir_complex_zero_free Δ L A C (fun _ => a0*Complex.exp w) a ha hA hsmall
      (fun _ => hdisc w hw)).1
  have hd := logDerivative_open_diff Z hZ
  have hD (w : ℂ) (hw : w∈closedBall c (2*r)) :
      DifferentiableAt ℂ (logDerivative Z) w := (hd w (hU hw)).differentiableAt (hO.mem_nhds (hU hw))
  have hD' (w : ℂ) (hw : w∈closedBall c r) :
      DifferentiableAt ℂ (deriv (logDerivative Z)) w := by
    have hw' := hU (closedBall_subset_closedBall (show r≤2*r by linarith) hw)
    exact (hd.deriv hO w hw').differentiableAt (hO.mem_nhds hw')
  exact (cauchy_two_on_double_disc _ c r _ hr hD hD' (fun w hw =>
    logActivity_logDerivative_norm Δ L A C a0 w a ha hA hsmall (hdisc w hw))).2

theorem ordinaryVariance_approx
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a aR r : ℝ) (ha : 0≤a) (haR : 0≤aR) (hr : 0<r) (hA : Admissible Δ L A C)
    (hsmall : aR*(1+(Δ:ℝ))≤1/16) (hF : ∀ v∈L,Compatible A C {v})
    (hdisc : ∀ w∈closedBall (0:ℂ) (2*r),‖(a:ℂ)*Complex.exp w‖≤aR) :
    |ordinaryVariance L A C a-(L.card:ℝ)*a/(1+a)^2|≤8*(L.card:ℝ)*aR^2*(Δ:ℝ)/r := by
  let Z := logActivityPartition L A C (a:ℂ)
  let G := logDerivative Z
  let f (w : ℂ) := (L.card:ℂ)*((a:ℂ)*Complex.exp w)/(1+(a:ℂ)*Complex.exp w)
  have hErr : logActivityError L A C (a:ℂ)=fun w => G w-f w := rfl
  have hf : HasDerivAt f ((L.card:ℂ)*(a:ℂ)/(1+(a:ℂ))^2) 0 := by
    have hN : 1+(a:ℂ)≠0 := by exact_mod_cast (show 1+a≠0 by linarith)
    have he := ((Complex.hasDerivAt_exp (0:ℂ)).const_mul (a:ℂ))
    have hden := (hasDerivAt_const (0:ℂ) (1:ℂ)).add he
    have hnum := he.const_mul (L.card:ℂ)
    rw [Complex.exp_zero,mul_one] at hden hnum
    have hx : 1+(a:ℂ)*Complex.exp 0≠0 := by simpa using hN
    have h := hnum.div hden hx
    convert h using 1
    simp
    ring
  have hZ := differentiable_logActivityPartition L A C (a:ℂ)
  have hN : Z 0≠0 := (reservoir_complex_zero_free Δ _ _ _ (fun _ => (a:ℂ)*Complex.exp 0) aR haR hA hsmall
    (fun _ => hdisc 0 (mem_closedBall_self (by linarith)))).1
  have hO : IsOpen {w : ℂ | Z w≠0} := isOpen_ne_fun hZ.continuous continuous_const
  have hD : DifferentiableAt ℂ G 0 :=
    (logDerivative_open_diff Z hZ 0 hN).differentiableAt (hO.mem_nhds hN)
  have h' := (logActivityError_cauchy Δ L A C (a:ℂ) 0 aR r haR hr hA hsmall hF hdisc).1
  rw [hErr,(hD.hasDerivAt.fun_sub hf).deriv] at h'
  change ‖deriv (logDerivative Z) 0-((L.card:ℂ)*(a:ℂ)/(1+(a:ℂ))^2)‖≤_ at h'
  rw [(reservoir_cumulants_mean_variance L A C Δ hA a ha).2] at h'
  have he : (↑(ordinaryVariance L A C a):ℂ)-(L.card:ℂ)*(a:ℂ)/(1+(a:ℂ))^2 =
      ((ordinaryVariance L A C a-(L.card:ℝ)*a/(1+a)^2:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h'
  exact h'

end JSP960.BookPrivateCavity.SameM.Reservoir
