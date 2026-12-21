module

public import Response.SATSign.OrbitCharacter
public import Response.SATSign.StripBounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
@[expose] public section

namespace Response.SATSign
open Complex Set Metric Finset Filter

noncomputable def binSeries (z p : ℂ) : ℂ := ∑' h : ℕ, betaCoeff z h * p^h
noncomputable def binSeriesD (z p : ℂ) : ℂ :=
  ∑' h : ℕ, (h+1:ℕ) * betaCoeff z (h+1)*p^h

theorem binSeries_summable {z p : ℂ} {M : ℝ} (hM : ∀ n, ‖betaCoeff z n‖ ≤ M)
    (hp : ‖p‖<1) : Summable (fun h => betaCoeff z h*p^h) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left M)
  intro h
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (hM h) (pow_nonneg (norm_nonneg _) _)

theorem binSeriesD_summable {z p : ℂ} {M : ℝ} (hM : ∀ n, ‖betaCoeff z n‖ ≤ M)
    (hp : ‖p‖<1) : Summable (fun h : ℕ => (h+1:ℕ)*betaCoeff z (h+1)*p^h) := by
  have hh := ((hasSum_choose_mul_geometric_of_norm_lt_one 1
    (show ‖‖p‖‖<1 by simpa only [Real.norm_of_nonneg (norm_nonneg p)] using hp)).summable).mul_left M
  simp only [Nat.choose_one_right] at hh
  apply Summable.of_norm_bounded hh
  intro h
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have h := mul_le_mul_of_nonneg_left (hM (h+1)) (Nat.cast_nonneg (α:=ℝ) (h+1))
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  ring

theorem binSeries_zero (z : ℂ) : binSeries z 0 = 1 := by
  rw [binSeries,tsum_eq_single 0, betaCoeff]
  · simp
  · intro i hi
    rw [zero_pow hi,mul_zero]

theorem binSeries_hasDerivAt {z p : ℂ} {M : ℝ} (hM : ∀ n, ‖betaCoeff z n‖≤M)
    (hp : ‖p‖<1) : HasDerivAt (binSeries z) (binSeriesD z p) p := by
  let r := (1+‖p‖)/2
  have hr : 0<r := by unfold r; linarith [norm_nonneg p]
  have hR : r<1 := by unfold r; linarith
  have hpR : p ∈ Metric.ball 0 r := by
    rw [mem_ball,dist_zero_right]
    unfold r
    linarith
  let u (n : ℕ) := M*(n+1:ℕ)*r^n
  have hu : Summable u := by
    have hh := ((hasSum_choose_mul_geometric_of_norm_lt_one 1
      (show ‖r‖<1 by simpa only [Real.norm_of_nonneg hr.le] using hR)).summable).mul_left M
    simpa [u,Nat.choose_one_right,mul_assoc] using hh
  have hB := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0:ℂ) r)
    (g := fun (n : ℕ) x => betaCoeff z (n+1)*x^(n+1))
    (g' := fun (n : ℕ) x => (n+1:ℕ)*betaCoeff z (n+1)*x^n)
    (y₀ := (0:ℂ)) hu isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => by
      convert ((hasDerivAt_id y).pow (n+1)).const_mul (betaCoeff z (n+1)) using 1
      · simp
      · simp [mul_comm,mul_left_comm,mul_assoc])
    (fun n y hy => by
      have hy' : ‖y‖≤r := by
        rw [mem_ball,dist_zero_right] at hy
        exact hy.le
      have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
      simp only [u,norm_mul,norm_pow,Complex.norm_natCast]
      calc
        _ ≤ ((n+1:ℕ):ℝ)*M*r^n := mul_le_mul
          (mul_le_mul_of_nonneg_left (hM _) (Nat.cast_nonneg _))
          (pow_le_pow_left₀ (norm_nonneg y) hy' n)
          (pow_nonneg (norm_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) hM0)
        _ = _ := by ring)
    (mem_ball_self hr)
    (by simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℂ)))) hpR
  have hD := hB.const_add (1:ℂ)
  have he : binSeries z =ᶠ[nhds p] fun x =>
      1+∑' n : ℕ,betaCoeff z (n+1)*x^(n+1) := by
    filter_upwards [isOpen_ball.mem_nhds hpR] with y hy
    have hy' : ‖y‖<r := by simpa [mem_ball,dist_zero_right] using hy
    have hS := binSeries_summable hM (hy'.trans hR)
    unfold binSeries
    simpa [sum_range_one,betaCoeff] using (hS.sum_add_tsum_nat_add 1).symm
  exact he.hasDerivAt_iff.mpr hD

theorem binRecurrence (z : ℂ) (n : ℕ) :
    (n+1:ℕ)*betaCoeff z (n+1) = ((n:ℂ)-z)*betaCoeff z n := by
  rw [betaCoeff]
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem binSeries_ode {z p : ℂ} {M : ℝ} (hM : ∀ n, ‖betaCoeff z n‖≤M)
    (hp : ‖p‖<1) : (1-p)*binSeriesD z p = -z*binSeries z p := by
  have hs := binSeries_summable hM hp
  have hd := binSeriesD_summable hM hp
  let F (n : ℕ) := (n:ℂ)*betaCoeff z n*p^n
  have hshift (n : ℕ) : F (n+1) = p*((n+1:ℕ)*betaCoeff z (n+1)*p^n) := by
    unfold F
    rw [pow_succ]
    ring
  have hf : Summable F := (summable_nat_add_iff 1).mp (by simpa only [hshift] using hd.mul_left p)
  have hF : (∑' n,F n) = p*binSeriesD z p := by
    rw [← hf.sum_add_tsum_nat_add 1,sum_range_one,show F 0=0 by simp [F],zero_add]
    simp_rw [hshift,tsum_mul_left,binSeriesD]
  have hstep : binSeriesD z p = (∑' n,F n)-z*(∑' n,betaCoeff z n*p^n) := by
    rw [← tsum_mul_left,← Summable.tsum_sub hf (hs.mul_left z)]
    apply tsum_congr
    intro n
    rw [← mul_assoc,binRecurrence]
    unfold F
    ring
  rw [hF] at hstep
  unfold binSeries
  linear_combination hstep

/-- The generalized binomial identity: the series solves the initial-value
problem on the unit disk, so no branch choice is inferred from numerical
Fourier coefficients. -/
theorem binSeries_eq_character {z p : ℂ} {M : ℝ} (hM : ∀ n, ‖betaCoeff z n‖≤M)
    (hp : ‖p‖<1) : binSeries z p = Complex.exp (Complex.log (1-p)*z) := by
  let S := ball (0:ℂ) 1
  let f := fun y => binSeries z y * Complex.exp (Complex.log (1-y)*(-z))
  have hbp : p∈S := by simpa [S,mem_ball,dist_zero_right] using hp
  have hS : IsOpen S := isOpen_ball
  have hpS : IsPreconnected S := (convex_ball _ _).isPreconnected
  have hf (y) (hy : y∈S) : HasDerivAt f 0 y := by
    have hY : ‖y‖<1 := by simpa [S,mem_ball,dist_zero_right] using hy
    have hx : 1-y∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [sub_re,one_re]
      linarith [Complex.re_le_norm y]))
    have h0 : 1-y ≠ 0 := Complex.slitPlane_ne_zero hx
    have hd := binSeries_hasDerivAt hM hY
    have hlog : HasDerivAt (fun w : ℂ => Complex.log (1-w)) (-(1-y)⁻¹) y := by
      convert (((hasDerivAt_const y (1:ℂ)).sub (hasDerivAt_id y)).clog hx) using 1
      · funext w
        rfl
      · simp only [Pi.sub_apply,id_eq,zero_sub,div_eq_mul_inv,neg_one_mul]
    have hm := (hlog.mul_const (-z)).cexp
    have hProd := hd.mul hm
    have hODE := binSeries_ode hM hY
    have hzero : binSeriesD z y = -(z*binSeries z y)/(1-y) := by
      apply (eq_div_iff h0).mpr
      linear_combination hODE
    convert hProd using 1
    rw [hzero]
    ring
  have he := hS.is_const_of_deriv_eq_zero hpS
    (fun y hy => (hf y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hf y hy).deriv) hbp (mem_ball_self (by norm_num))
  have h1 : f 0=1 := by simp [f,binSeries_zero]
  rw [h1] at he
  have hx : Complex.exp (Complex.log (1-p)*(-z)) =
      (Complex.exp (Complex.log (1-p)*z))⁻¹ := by rw [mul_neg,Complex.exp_neg]
  dsimp only [f] at he
  rw [hx] at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).1 he |>.trans (one_mul _)

end Response.SATSign
