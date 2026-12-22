module

public import CriticalQueryTrueResidualForestSixthMass
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {Ω : Type*}

theorem forest_sixth_tangent (x a : ℝ) (hx : 0≤x) (ha : 0≤a) :
    a^6+6*a^5*(x-a)≤x^6 := by
  have hnon : 0≤(x-a)^2*(x^4+2*a*x^3+3*a^2*x^2+4*a^3*x+5*a^4) := by positivity
  nlinarith only [hnon]

theorem forest_sixth_jensen (O : Finset Ω) (w X : Ω→ℝ)
    (hw : ∀ i ∈ O,0≤w i) (hw1 : ∑ i ∈ O,w i=1) (hX : ∀ i ∈ O,0≤X i) :
    (forestExpect O w X)^6≤forestExpect O w (fun i=>(X i)^6) := by
  let a := forestExpect O w X
  have ha : 0≤a := sum_nonneg (fun i hi=>mul_nonneg (hw i hi) (hX i hi))
  have h := sum_le_sum (s:=O) (fun i hi=>mul_le_mul_of_nonneg_left (forest_sixth_tangent (X i) a (hX i hi) ha) (hw i hi))
  have e : (∑ i ∈ O,w i*(a^6+6*a^5*(X i-a)))=a^6 := by
    have h1 : (∑ i ∈ O, w i * (6*a^5*(X i-a))) =
        6*a^5*((∑ i ∈ O,w i*X i)-(∑ i ∈ O,w i)*a) := by
      rw [sum_mul,←sum_sub_distrib,mul_sum]
      exact sum_congr rfl (fun i hi=>by ring)
    rw [show (∑ i ∈ O,w i*(a^6+6*a^5*(X i-a))) =
      (∑ i ∈ O,w i*a^6)+(∑ i ∈ O,w i*(6*a^5*(X i-a))) from by
        simp only [mul_add,sum_add_distrib], h1,←sum_mul,hw1,one_mul,one_mul]
    change a^6+6*a^5*(a-a)=_
    ring
  rw [e] at h
  exact h

/-- First moment of the genuine closed-six counts plus the first moment of
the degree already yields a polynomial upper tail of the nonnegative
sixth excess; no second moment of single-edge probabilities is needed
for this part (degree regularity is a separate input). -/
theorem forest_sixth_excess_tail (O : Finset Ω) (w X tr : Ω→ℝ)
    (d u a : ℝ) (hd : 0<d) (hu : u≤1) (ha : 0<a)
    (hw : ∀ i ∈ O,0≤w i) (hw1 : ∑ i ∈ O,w i=1)
    (hX : ∀ i ∈ O,0≤X i) (htr : ∀ i ∈ O,(X i)^6≤tr i)
    (hMu : d*(1-u)≤forestExpect O w X)
    (hTrace : forestExpect O w tr≤d^6*(1+u)) :
    (∑ i ∈ O,if a*d^6≤tr i-(X i)^6 then w i else 0)≤7*u/a := by
  classical
  have hJ := forest_sixth_jensen O w X hw hw1 hX
  have hMu6 := pow_le_pow_left₀ (mul_nonneg hd.le (sub_nonneg.mpr hu)) hMu 6
  have hB0 : (1-6*u)≤(1-u)^6 := by
    have h := one_add_mul_le_pow (a:= -u) (by linarith : (-2:ℝ)≤-u) 6
    simpa [sub_eq_add_neg] using h
  have hB := mul_le_mul_of_nonneg_left hB0 (pow_nonneg hd.le 6)
  have hM : d^6*(1-6*u)≤forestExpect O w (fun i=>(X i)^6) := by
    refine hB.trans (Eq.trans_le ?_ (hMu6.trans hJ))
    rw [mul_pow]
  have hE : forestExpect O w (fun i=>tr i-(X i)^6)≤7*u*d^6 := by
    have hEq : forestExpect O w (fun i=>tr i-(X i)^6) =
        forestExpect O w tr-forestExpect O w (fun i=>(X i)^6) := by
      simp only [forestExpect,mul_sub,sum_sub_distrib]
    rw [hEq]
    nlinarith only [hM,hTrace]
  apply (le_div_iff₀ ha).2
  have hpos : 0<d^6 := pow_pos hd _
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ = ∑ i ∈ O, (if a*d^6≤tr i-(X i)^6 then w i else 0)*(a*d^6) := by
      rw [←sum_mul]; ring
    _ ≤ forestExpect O w (fun i=>tr i-(X i)^6) := by
      apply sum_le_sum
      intro i hi
      by_cases h : a*d^6≤tr i-(X i)^6
      · simp only [ite_eq_left h]
        exact mul_le_mul_of_nonneg_left h (hw i hi)
      · simp only [ite_eq_right h,zero_mul]
        exact mul_nonneg (hw i hi) (sub_nonneg.mpr (htr i hi))
    _ ≤ _ := hE

end
end JSP960.CriticalQuery.FixedSample
