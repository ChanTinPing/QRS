module

public import BookPrivateCavitySameMReservoirZeroFree
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

omit [DecidableEq K] in
theorem partition_congr_activity (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z z' : E→ℂ) (h : ∀ x∈L,z x=z' x) :
    partition L A C z=partition L A C z' := by
  unfold partition
  refine Finset.sum_congr rfl fun S hS => ?_
  by_cases hA : Compatible A C S
  · simp only [ite_eq_left hA]
    exact Finset.prod_congr rfl (fun x hx => h x ((Finset.mem_powerset.mp hS) hx))
  · simp only [ite_eq_right hA]

omit [DecidableEq K] in
theorem partition_single_variable_affine (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (v : E) (hv : v∈L) (t : ℂ) :
    partition L A C (Function.update z v t)=
      partition (L.erase v) (zeroConstraints A C v) C z
      +t*partition (L.erase v) A (oneConstraints C v) z := by
  rw [partition_delete L A C _ v hv,Function.update_self v t z]
  have h (x : E) (hx : x∈L.erase v) : Function.update z v t x=z x :=
    Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [partition_congr_activity _ _ _ _ _ h,partition_congr_activity _ _ _ _ _ h]

omit [DecidableEq K] in
theorem partition_single_variable_derivative (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (v : E) (hv : v∈L) (t : ℂ) :
    HasDerivAt (fun w : ℂ => partition L A C (Function.update z v w))
      (partition (L.erase v) A (oneConstraints C v) z) t := by
  simp_rw [partition_single_variable_affine L A C z v hv]
  convert (hasDerivAt_const (x:=t) (c:=partition (L.erase v) (zeroConstraints A C v) C z)).add
    ((hasDerivAt_id t).mul_const (partition (L.erase v) A (oneConstraints C v) z)) using 1
  all_goals first | rfl | simp

private theorem norm_one_add_lower (s : ℂ) : 1-‖s‖≤‖(1:ℂ)+s‖ := by
  have h := norm_sub_le (1+s) s
  have he : (1:ℂ)+s-s=1 := by ring
  rw [he,norm_one] at h
  linarith

theorem reservoir_log_derivative_coordinate (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/16) (hz : ∀ x,‖z x‖≤a)
    (v : E) (hv : v∈L) (hF : Compatible A C {v}) :
    ‖(deriv (fun w : ℂ => partition L A C (Function.update z v w)) (z v)) /
      partition L A C z - 1/(1+z v)‖≤8*a*(Δ:ℝ) := by
  rw [(partition_single_variable_derivative L A C z v hv (z v)).deriv]
  let Z := partition L A C z
  let Z0 := partition (L.erase v) (zeroConstraints A C v) C z
  let Z1 := partition (L.erase v) A (oneConstraints C v) z
  let S := Z1/Z0
  have h0 : Z0≠0 :=
    (reservoir_complex_zero_free Δ _ _ _ z a ha (admissible_zero hA v) hsmall hz).1
  have hS : ‖S-1‖≤4*a*(Δ:ℝ) := reservoir_ratio_near_one Δ L A C z a ha hA hsmall hz v hv hF
  have hZ : Z=Z0*(1+z v*S) := by
    have h := partition_delete L A C z v hv
    change Z=Z0+z v*Z1 at h
    rw [h]
    unfold S
    field_simp [h0]
  have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have hs : ‖S‖≤3/2 := by
    have h := norm_add_le (S-1) (1:ℂ)
    have he : S-1+1=S := by ring
    rw [he,norm_one] at h
    nlinarith only [h,hS,hsmall,ha]
  have hr : ‖z v*S‖≤(3/2)*a := by
    rw [norm_mul]
    have h := mul_le_mul (hz v) hs (norm_nonneg _) ha
    simpa [mul_comm] using h
  have hDS : (3/4:ℝ)≤‖1+z v*S‖ := by linarith [norm_one_add_lower (z v*S)]
  have hDv : (3/4:ℝ)≤‖1+z v‖ := by linarith [norm_one_add_lower (z v),hz v]
  have hD : (1/2:ℝ)≤‖(1+z v*S)*(1+z v)‖ := by
    rw [norm_mul]
    have h := mul_le_mul hDS hDv (by norm_num) (norm_nonneg _)
    nlinarith
  have hS0 : 1+z v*S≠0 := fun h => by rw [h,norm_zero] at hDS; norm_num at hDS
  have hSv : 1+z v≠0 := fun h => by rw [h,norm_zero] at hDv; norm_num at hDv
  change ‖Z1/Z-1/(1+z v)‖≤_
  have he : Z1/Z-1/(1+z v)=(S-1)/((1+z v*S)*(1+z v)) := by
    rw [hZ]
    have hSg : Z0*S=Z1 := by unfold S; exact mul_div_cancel₀ _ h0
    rw [←hSg]
    rw [mul_div_mul_left _ _ h0, div_sub_div _ _ hS0 hSv]
    congr 1
    ring
  rw [he,norm_div]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hD)).mpr
  have hc : 0≤8*a*(Δ:ℝ) := by positivity
  have h' := mul_le_mul_of_nonneg_left hD hc
  nlinarith only [hS,h']

end JSP960.BookPrivateCavity.SameM.Reservoir
