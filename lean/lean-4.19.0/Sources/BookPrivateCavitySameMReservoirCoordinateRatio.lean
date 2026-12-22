module

public import BookPrivateCavitySameMReservoirDerivative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

private theorem norm_one_add_bound (s : ℂ) : 1-‖s‖≤‖(1:ℂ)+s‖ := by
  have h := norm_sub_le (1+s) s
  have he : (1:ℂ)+s-s=1 := by ring
  rw [he,norm_one] at h
  linarith

theorem reservoir_coordinate_ratio (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/16) (hz : ∀ x,‖z x‖≤a)
    (v : E) (hv : v∈L) (hF : Compatible A C {v}) (y : ℂ) (hy : ‖y‖≤a) :
    ‖(partition L A C (Function.update z v y)/partition L A C z)*((1+z v)/(1+y))-1‖
      ≤8*a*(Δ:ℝ)*‖y-z v‖ := by
  let Z0 := partition (L.erase v) (zeroConstraints A C v) C z
  let Z1 := partition (L.erase v) A (oneConstraints C v) z
  let S := Z1/Z0
  have h0 : Z0≠0 := (reservoir_complex_zero_free Δ _ _ _ z a ha (admissible_zero hA v) hsmall hz).1
  have hS : ‖S-1‖≤4*a*(Δ:ℝ) := reservoir_ratio_near_one Δ L A C z a ha hA hsmall hz v hv hF
  have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have hSn : ‖S‖≤3/2 := by
    have h := norm_add_le (S-1) (1:ℂ)
    have he : S-1+1=S := by ring
    rw [he,norm_one] at h
    nlinarith only [h,hS,hsmall,ha]
  have hr : ‖z v*S‖≤(3/2)*a := by
    rw [norm_mul]
    have h := mul_le_mul (hz v) hSn (norm_nonneg _) ha
    simpa [mul_comm] using h
  have hsden : (3/4:ℝ)≤‖1+z v*S‖ := by linarith [norm_one_add_bound (z v*S)]
  have hyden : (3/4:ℝ)≤‖1+y‖ := by linarith [norm_one_add_bound y]
  have hD : (1/2:ℝ)≤‖(1+z v*S)*(1+y)‖ := by
    rw [norm_mul]
    have h := mul_le_mul hsden hyden (by norm_num) (norm_nonneg _)
    nlinarith
  have hS0 : 1+z v*S≠0 := fun h => by rw [h,norm_zero] at hsden; norm_num at hsden
  have hY0 : 1+y≠0 := fun h => by rw [h,norm_zero] at hyden; norm_num at hyden
  have hZp (t : ℂ) : partition L A C (Function.update z v t)=Z0*(1+t*S) := by
    rw [partition_single_variable_affine L A C z v hv]
    change Z0+t*Z1=_
    unfold S
    field_simp [h0]
  have hzself : Function.update z v (z v)=z := by
    funext x
    by_cases h : x=v
    · subst x
      simp
    · simp [Function.update_of_ne h]
  have heq : (partition L A C (Function.update z v y)/partition L A C z)*((1+z v)/(1+y))-1 =
      ((y-z v)*(S-1))/((1+z v*S)*(1+y)) := by
    have hOrig := hZp (z v)
    rw [hzself] at hOrig
    rw [hZp y, hOrig, mul_div_mul_left _ _ h0, div_mul_div_comm,
      div_sub_one (mul_ne_zero hS0 hY0)]
    congr 1
    ring
  rw [heq,norm_div,norm_mul]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hD)).mpr
  have h' := mul_le_mul_of_nonneg_left hS (norm_nonneg (y-z v))
  have h'' := mul_le_mul_of_nonneg_left hD
    (show 0≤8*a*(Δ:ℝ)*‖y-z v‖ by positivity)
  nlinarith only [h',h'']

end JSP960.BookPrivateCavity.SameM.Reservoir
