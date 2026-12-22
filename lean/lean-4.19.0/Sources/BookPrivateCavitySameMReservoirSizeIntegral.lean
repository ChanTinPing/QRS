module

public import BookPrivateCavitySameMReservoirCauchy
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators Topology Interval
variable {E K : Type*} [DecidableEq E]

private theorem integral_exp_mul_complex_local {c : ℂ} (hc : c≠0) (a b : ℝ) :
    (∫ x : ℝ in a..b, Complex.exp (c*x)) = (Complex.exp (c*b)-Complex.exp (c*a))/c := by
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (c*y)/c) (Complex.exp (c*x)) x := by
    have h := ((Complex.hasDerivAt_exp (c*(x:ℂ))).comp (x:ℂ)
      ((hasDerivAt_id (x:ℂ)).const_mul c)).div_const c
    have hh := h.comp_ofReal (z:=x)
    simpa [mul_div_cancel_right₀ _ hc, mul_comm c (Complex.exp (c*(x:ℂ)))] using hh
  have hi : IntervalIntegrable (fun x : ℝ => Complex.exp (c*x)) MeasureTheory.volume a b := by
    have h : Continuous (fun x : ℝ => Complex.exp (c*x)) := by fun_prop
    exact h.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hi,sub_div]

theorem size_character_circle_integral (k t : ℕ) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi, Complex.exp (((k:ℂ)-(t:ℂ))*Complex.I*θ)) =
      if k=t then ((2*Real.pi:ℝ):ℂ) else (0:ℂ) := by
  by_cases h : k=t
  · subst t
    simp [intervalIntegral.integral_const]
    ring
  · rw [ite_eq_right h]
    let c := ((k:ℂ)-(t:ℂ))*Complex.I
    have hc : c≠0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
    change (∫ θ : ℝ in (-Real.pi)..Real.pi, Complex.exp (c*θ))=0
    rw [integral_exp_mul_complex_local hc _ _]
    have he : c*(Real.pi:ℂ)=c*((-Real.pi:ℝ):ℂ)+(((k:ℤ)-(t:ℤ)):ℂ)*(2*Real.pi*Complex.I) := by
      unfold c
      push_cast
      ring
    have hPeriod : Complex.exp ((↑(↑k : ℤ)-↑(↑t : ℤ))*(2*(Real.pi:ℂ)*Complex.I))=1 := by
      simpa only [Int.cast_sub] using Complex.exp_int_mul_two_pi_mul_I ((k:ℤ)-(t:ℤ))
    rw [he,Complex.exp_add,hPeriod,mul_one,sub_self,zero_div]

theorem ordinary_size_circle_inversion (L : Finset E) (A : Finset K) (C : K→Finset E)
    (a : ℝ) (t : ℕ) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi,
      Complex.exp (-(t:ℂ)*Complex.I*θ)*logActivityPartition L A C (a:ℂ) (Complex.I*θ)) =
      (2*Real.pi:ℝ)*exactSizeSigned L A C ∅ a t := by
  unfold logActivityPartition partition exactSizeSigned
  simp only [Finset.prod_const]
  have hf (θ : ℝ) : Complex.exp (-(t:ℂ)*Complex.I*θ)*
      (∑ I∈L.powerset,if Compatible A C I then ((a:ℂ)*Complex.exp (Complex.I*θ))^I.card else 0)=
      ∑ I∈L.powerset,if Compatible A C I then
        (a:ℂ)^I.card*Complex.exp (((I.card:ℂ)-(t:ℂ))*Complex.I*θ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    split
    · rw [mul_pow,←Complex.exp_natCast_mul]
      rw [mul_comm, mul_assoc, ←Complex.exp_add]
      congr 2
      ring
    · simp
  simp_rw [hf]
  have hInt (I : Finset E) : IntervalIntegrable (fun θ : ℝ => if Compatible A C I then
        (a:ℂ)^I.card*Complex.exp (((I.card:ℂ)-(t:ℂ))*Complex.I*θ) else 0)
       MeasureTheory.volume (-Real.pi) Real.pi := by
    by_cases hC : Compatible A C I
    · simp only [ite_eq_left hC]
      have h : Continuous (fun θ : ℝ => (a:ℂ)^I.card*Complex.exp (((I.card:ℂ)-(t:ℂ))*Complex.I*θ)) := by fun_prop
      exact h.intervalIntegrable _ _
    · simp [hC]
  rw [intervalIntegral.integral_finsetSum (fun I _ => hInt I),Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  by_cases hC : Compatible A C I
  · simp only [hC,ite_true,true_and]
    rw [intervalIntegral.integral_const_mul,size_character_circle_integral]
    by_cases h : I.card=t
    · simp [h,signedActivitySet,Finset.prod_const,mul_comm]
    · simp [h]
  · simp [hC]

end JSP960.BookPrivateCavity.SameM.Reservoir
