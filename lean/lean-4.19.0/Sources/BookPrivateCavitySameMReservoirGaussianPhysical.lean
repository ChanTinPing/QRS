module

public import BookPrivateCavitySameMReservoirGaussianRescale
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology Interval
open Filter Set Metric
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

theorem imag_disc_activity_le (a : ℝ) (ha : 0≤a) (θ : ℝ) (w : ℂ)
    (hw : w∈closedBall (Complex.I*θ) (1/2)) :
    ‖(a:ℂ)*Complex.exp w‖≤Real.exp 1*a := by
  have hDist := mem_closedBall.mp hw
  rw [Complex.dist_eq] at hDist
  have hRePos : w.re≤1/2 := by
    have hRe := (le_abs_self _).trans (Complex.abs_re_le_norm (w-Complex.I*θ))
    have he : (w-Complex.I*θ).re=w.re := by simp [Complex.mul_re]
    rw [he] at hRe
    linarith
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,Complex.norm_exp,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) ha

theorem ordinaryVariance_scale
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : Real.exp 1*a*(1+(Δ:ℝ))≤1/16)
    (hprec : (Real.exp 1)^2*a*(Δ:ℝ)≤1/128)
    (hF : ∀ v∈L,Compatible A C {v}) :
    (L.card:ℝ)*a/4≤ordinaryVariance L A C a ∧
      ordinaryVariance L A C a≤2*(L.card:ℝ)*a := by
  have hE : 1≤Real.exp 1 := by simp
  have ha' : a≤1/16 := by
    have h := mul_le_mul_of_nonneg_right hE ha
    have hT : 0≤Real.exp 1*a*(Δ:ℝ) := by positivity
    nlinarith only [h,hT,hsmall]
  have hd (w : ℂ) (hw : w∈closedBall 0 (2*(1/4:ℝ))) : ‖(a:ℂ)*Complex.exp w‖≤Real.exp 1*a := by
    apply imag_disc_activity_le a ha 0 w
    norm_num [Complex.mul_re] at hw ⊢
    exact hw
  have h := ordinaryVariance_approx Δ L A C a (Real.exp 1*a) (1/4) ha (by positivity) (by norm_num)
    hA hsmall hF hd
  have hp : 8*(L.card:ℝ)*(Real.exp 1*a)^2*(Δ:ℝ)/(1/4)≤ (L.card:ℝ)*a/4 := by
    have he := mul_le_mul_of_nonneg_right hprec (show 0≤(L.card:ℝ)*a by positivity)
    nlinarith only [he]
  have hAbs := abs_le.mp (h.trans hp)
  have hPos : 0<(1+a)^2 := sq_pos_of_pos (by linarith)
  have hBaseL : (L.card:ℝ)*a/2≤(L.card:ℝ)*a/(1+a)^2 := by
    apply (le_div_iff₀ hPos).mpr
    have hsq : (1+a)^2≤2 := by nlinarith [mul_nonneg ha (show 0≤(1/16:ℝ)-a by linarith)]
    have he := mul_le_mul_of_nonneg_left hsq (show 0≤(L.card:ℝ)*a/2 by positivity)
    nlinarith only [he]
  have hBaseU : (L.card:ℝ)*a/(1+a)^2≤(L.card:ℝ)*a := by
    apply (div_le_iff₀ hPos).mpr
    have hsq : (1:ℝ)≤(1+a)^2 := by nlinarith
    have hab := mul_le_mul_of_nonneg_left hsq (show 0≤(L.card:ℝ)*a by positivity)
    simpa using hab
  constructor <;> nlinarith only [hAbs.1,hAbs.2,hBaseL,hBaseU,
    mul_nonneg (show (0:ℝ)≤L.card by positivity) ha]

theorem reservoir_gaussian_actual_factor
    (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a s : ℝ) (ha : 0≤a) (hs : 0≤s) (hA : Admissible Δ L A C)
    (hsmall : Real.exp 1*a*(1+(Δ:ℝ))≤1/16)
    (hprec : (Real.exp 1)^2*a*(Δ:ℝ)≤1/128)
    (hF : ∀ v∈L,Compatible A C {v}) :
    let V := ordinaryVariance L A C a
    ∃ r : ℂ, ‖r‖≤(128*Real.exp 1*V)*s^3 ∧
      centeredCharacteristic (logActivityPartition L A C (a:ℂ)) (ordinaryMean L A C a) s =
        (gaussianChar V s:ℂ)*Complex.exp r := by
  let Z := logActivityPartition L A C (a:ℂ)
  let V := ordinaryVariance L A C a
  have hV := (ordinaryVariance_scale Δ L A C a ha hA hsmall hprec hF).1
  have hE : 1≤Real.exp 1 := by simp
  have hsmall' : a*(1+(Δ:ℝ))≤1/16 := by
    have h := mul_le_mul_of_nonneg_right hE (show 0≤a*(1+(Δ:ℝ)) by positivity)
    nlinarith only [h,hsmall]
  have hN (θ : ℝ) : Z (Complex.I*θ)≠0 :=
    (reservoir_complex_zero_free Δ _ _ _ (fun _ => (a:ℂ)*Complex.exp (Complex.I*θ)) a ha hA hsmall'
      (fun _ => by simp [norm_mul,Complex.norm_real,abs_of_nonneg ha,Complex.norm_exp,Complex.mul_re])).1
  have hD := differentiable_logActivityPartition L A C (a:ℂ)
  obtain ⟨hμ,hVar⟩ := reservoir_cumulants_mean_variance L A C Δ hA a ha
  apply centeredCharacteristic_gaussian_factor Z hD hN _ V s (128*Real.exp 1*V) hs
    (show 0≤128*Real.exp 1*V by
      have h0 : 0≤V := (by positivity : 0≤(L.card:ℝ)*a/4).trans hV
      positivity) hμ hVar
  intro θ _
  have h := logActivity_logDerivative_third_bound Δ L A C (a:ℂ) (Complex.I*θ) (Real.exp 1*a) (1/4)
    (by positivity) (by norm_num) hA hsmall (fun w hw => imag_disc_activity_le a ha θ w (by
      norm_num at hw ⊢
      exact hw))
  apply h.trans
  change _≤128*Real.exp 1*ordinaryVariance L A C a
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left hV (show 0≤128*Real.exp 1 by positivity)]

end JSP960.BookPrivateCavity.SameM.Reservoir
