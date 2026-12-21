module

public import TrueFourCycleIndependentOffRealSignedStep
public import TrueFourCycleIndependentOffExactAcceptedLogGrid
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators

/-- Combine all sectors that have already been signed-summed (or
absolutely paid). The sector proof supplies a single L¹ budget at the
genuine pre-state, after its shared-clock integration. -/
theorem off_paid_sector_gradient_pairing
    {I J : Type*} (E : Finset I) (A : Finset J)
    (K : I → ℝ) (σ : J → I → ℝ) (g L : ℝ)
    (hg : 0≤g)
    (hGrad : ∀ e∈E, |K e|≤g)
    (hMass : ∑ j∈A,∑ e∈E,|σ j e| ≤ L) :
    |∑ j∈A,∑ e∈E,K e*σ j e|≤g*L := by
  calc
    _ ≤ ∑ j∈A, |∑ e∈E,K e*σ j e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈A,∑ e∈E, g*|σ j e| := by
      apply Finset.sum_le_sum
      intro j hj
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hGrad e he) (abs_nonneg _)
    _ = g*(∑ j∈A,∑ e∈E,|σ j e|) := by simp only [Finset.mul_sum]
    _ ≤ g*L := mul_le_mul_of_nonneg_left hMass hg

/-- Degree, root and normalizer units cancel before any time
averaging. This matches the old/repeated absolute error
p + p²h and the (already signed-summed) fresh error p(1+hζ). -/
theorem off_paid_sector_actual_step
    (R N p h roots q T M ζ : ℝ)
    (hN : 0<N) (hp : 0<p) (hh : 0<h) (hRoots : 0<roots)
    (_hq0 : 0≤q) (hMq : 0≤M) (hζ : 0≤ζ)
    (hLive : roots*h≤T) (hq : q≤(Real.sqrt h)⁻¹)
    (hScale : h=N*p^2)
    (hRaw : |R|≤M*Real.sqrt N/(Real.sqrt h) *
      (roots*q*p*(1+h*(p+ζ)))) :
    |R/T|≤(M*Real.sqrt N/(N*p))*(1/h+p+ζ) := by
  have hs : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have ht : 0<T := (mul_pos hRoots hh).trans_le hLive
  have hB : 0≤1+h*(p+ζ) := by positivity
  have hRaw' : |R|≤(M*Real.sqrt N/(Real.sqrt h)) *
      (roots*(Real.sqrt h)⁻¹*p*(1+h*(p+ζ))) := hRaw.trans (by
        gcongr)
  rw [abs_div,abs_of_pos ht]
  calc
    _ ≤ ((M*Real.sqrt N/(Real.sqrt h)) *
      (roots*(Real.sqrt h)⁻¹*p*(1+h*(p+ζ))))/(roots*h) :=
      (div_le_div_of_nonneg_right hRaw' ht.le).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hRoots hh) hLive)
    _ = (M*Real.sqrt N/(N*p))*(1/h+p+ζ) := by
      calc
        _ = (M*Real.sqrt N)*p*(1+h*(p+ζ))/((Real.sqrt h)^2*h) := by
          field_simp [hh.ne',hRoots.ne',hs.ne']
          ring
        _ = _ := by
          rw [Real.sq_sqrt hh.le]
          have hInv : (1/h+p+ζ)*h=1+h*(p+ζ) := by
            field_simp [hh.ne']
            ring
          have hpH : p/h=1/(N*p) := by
            apply (div_eq_div_iff hh.ne' (mul_ne_zero hN.ne' hp.ne')).mpr
            rw [hScale]
            ring
          rw [←hInv]
          calc
            _ = (M*Real.sqrt N)*(p/h)*(1/h+p+ζ) := by
              field_simp [hh.ne']
            _ = _ := by simp only [hpH,div_eq_mul_inv,one_mul]

/-- Convert pre-state paid cost to the exact log-mass weight. The
factor 3 is from the original accepted grid, not a resampled rate. -/
theorem off_paid_step_log_mass
    (M N m m0 p A : ℝ)
    (hM : 0≤M) (hN : 0<N) (hm : 0 < m) (_hm0 : 0 < m0)
    (hp : p=m/m0) (h0 : m0≤3*N^2) (hA : 0≤A) :
    (M*Real.sqrt N/(N*p))*A ≤
      (3/m)*(M*(N*Real.sqrt N)*A) := by
  have hL : M*Real.sqrt N/(N*p) ≤ (3/m)*(M*(N*Real.sqrt N)) := by
    subst p
    calc
      _ = (M*Real.sqrt N/(N*m))*m0 := by
        field_simp [hm.ne',_hm0.ne',hN.ne']
      _ ≤ (M*Real.sqrt N/(N*m))*(3*N^2) :=
        mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = _ := by
        field_simp [hm.ne',hN.ne']
        ring
  exact (mul_le_mul_of_nonneg_right hL hA).trans_eq (by ring)

end JSP960.TrueFourCycle
