module

public import BookPrivateCavitySameMReservoirCoordinateRatio
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

theorem reservoir_coordinate_contract (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (hz : ∀ x,‖z x‖≤a)
    (v : E) (hv : v∈L) (hF : Compatible A C {v}) (y : ℂ) (hy : ‖y‖≤a)
    (hbase : ‖1+y‖≤(1-a/4)*‖1+z v‖) :
    ‖partition L A C (Function.update z v y)/partition L A C z‖≤1-a/8 := by
  let r := partition L A C (Function.update z v y)/partition L A C z
  let f := r*((1+z v)/(1+y))
  have ha' : a≤1/256 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have hΔ : a*(Δ:ℝ)≤1/256 := by nlinarith
  have hZ : ‖y-z v‖≤2*a := (norm_sub_le _ _).trans (by linarith [hz v])
  have hFcoef : 0≤8*a*(Δ:ℝ) := by positivity
  have hf : ‖f-1‖≤a/16 := by
    have hsmall' : a*(1+(Δ:ℝ))≤1/16 := by linarith
    have haux := reservoir_coordinate_ratio Δ L A C z a ha hA hsmall' hz v hv hF y hy
    have h1 := haux.trans (mul_le_mul_of_nonneg_left hZ hFcoef)
    have h2 := mul_le_mul_of_nonneg_right hΔ ha
    change ‖f-1‖≤8*a*(Δ:ℝ)*(2*a) at h1
    nlinarith only [h1,h2]
  have hf' : ‖f‖≤1+a/16 := by
    have h := norm_add_le (f-1) (1:ℂ)
    have he : f-1+1=f := by ring
    rw [he,norm_one] at h
    linarith
  have hn (s : ℂ) (h : ‖s‖≤a) : 0<‖1+s‖ := by
    have h' := norm_sub_le (1+s) s
    have he : (1:ℂ)+s-s=1 := by ring
    rw [he,norm_one] at h'
    linarith
  have hre : r=f*((1+y)/(1+z v)) := by
    unfold f
    field_simp [norm_pos_iff.mp (hn _ hy),norm_pos_iff.mp (hn _ (hz v))]
  change ‖r‖≤_
  rw [hre,norm_mul,norm_div]
  have hind : ‖1+y‖/‖1+z v‖≤1-a/4 := (div_le_iff₀ (hn _ (hz v))).mpr hbase
  have h₂ := mul_le_mul hf' hind (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have h₂' : (1+a/16)*(1-a/4)≤1-a/8 := by nlinarith [sq_nonneg a]
  exact h₂.trans h₂'

private theorem norm_one_add_sq (z : ℂ) : ‖1+z‖^2=1+‖z‖^2+2*z.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im]
  ring

private theorem norm_one_sub_sq (z : ℂ) : ‖1-z‖^2=1+‖z‖^2-2*z.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
  ring

theorem independent_factor_bound (z y : ℂ) (a : ℝ) (ha : 0≤a) (ha' : a≤1/16)
    (hz : ‖z‖=a) (hy : ‖y‖=a) (hRe : a/2≤z.re-y.re) :
    ‖1+y‖≤(1-a/4)*‖1+z‖ := by
  have hZ : ‖1+z‖≤1+a := by
    have h := norm_add_le (1:ℂ) z
    simpa [hz] using h
  have hd : ‖1+z‖^2≤2 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hZ 2
    have h₂ := pow_le_pow_left₀ (show 0≤1+a by linarith)
      (show 1+a≤17/16 by linarith) 2
    nlinarith
  have hsq : ‖1+y‖^2≤(1-a/2)*‖1+z‖^2 := by
    have h := mul_le_mul_of_nonneg_left hd (show 0≤a/2 by linarith)
    have hm : ‖1+y‖^2 = ‖1+z‖^2-2*(z.re-y.re) := by
      rw [norm_one_add_sq y,norm_one_add_sq z,hy,hz]
      ring
    rw [hm]
    nlinarith only [hRe,h]
  have hpow : 1-a/2≤(1-a/4)^2 := by nlinarith [sq_nonneg a]
  have h := hsq.trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖1+z‖))
  have h' : ‖1+y‖^2≤((1-a/4)*‖1+z‖)^2 := by simpa only [mul_pow] using h
  have hRe' : 0≤(1-a/4)*‖1+z‖ := mul_nonneg (by linarith) (norm_nonneg _)
  simpa only [abs_of_nonneg (norm_nonneg (1+y)),abs_of_nonneg hRe'] using sq_le_sq.mp h'

theorem reservoir_sign_flip_contract (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (hz : ∀ x,‖z x‖≤a)
    (v : E) (hv : v∈L) (hF : Compatible A C {v}) (hmag : ‖z v‖=a) (hRe : a/2≤(z v).re) :
    ‖partition L A C (Function.update z v (-z v))/partition L A C z‖≤1-a/8 := by
  have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  apply reservoir_coordinate_contract Δ L A C z a ha hA hsmall hz v hv hF (-z v) (by simpa using hz v)
  exact independent_factor_bound _ _ a ha ha' hmag (by simp [hmag]) (by simp; linarith)

theorem reservoir_middle_factor_contract (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/256) (hz : ∀ x,‖z x‖≤a)
    (v : E) (hv : v∈L) (hF : Compatible A C {v}) (hvpos : z v=(a:ℂ))
    (y : ℂ) (hy : ‖y‖=a) (hyRe : y.re≤a/2) :
    ‖partition L A C (Function.update z v y)/partition L A C z‖≤1-a/8 := by
  have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  apply reservoir_coordinate_contract Δ L A C z a ha hA hsmall hz v hv hF y hy.le
  rw [hvpos]
  exact independent_factor_bound _ _ a ha ha' (by simp [Complex.norm_real,abs_of_nonneg ha]) hy
    (by simp; linarith)

end JSP960.BookPrivateCavity.SameM.Reservoir
