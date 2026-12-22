module

public import BookPrivateCavityBFLForwardNoiseFinal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Real Filter JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

/-- This is the quantitative payoff of removing one extra factor h
from the annealed absolute inventory. The resulting p⁻¹ is harmonic,
rather than paying a positive power of the starting density. -/
theorem degree_gate_sharp_inventory_identity (n p L : ℝ)
    (hn : 0<n) (hp : 0<p) (hL : 0≤L) :
    let h := n*p^2
    let d := n*p
    let ζ := L/Real.sqrt h
    Real.sqrt (ζ*p*h^2)/(n*d*h) =
      Real.sqrt L/(n^2*Real.sqrt (Real.sqrt n)*p) := by
  intro h d ζ
  have hn0 := hn.ne'
  have hp0 := hp.ne'
  have hS : 0<Real.sqrt n := Real.sqrt_pos.2 hn
  have hU : 0<Real.sqrt (Real.sqrt n) := Real.sqrt_pos.2 hS
  have hs : Real.sqrt n^2=n := Real.sq_sqrt hn.le
  have hu : Real.sqrt (Real.sqrt n)^2=Real.sqrt n := Real.sq_sqrt hS.le
  have hH : Real.sqrt h=Real.sqrt n*p := by
    dsimp [h]
    rw [Real.sqrt_mul hn.le,Real.sqrt_sq hp.le]
  have hInside : ζ*p*h^2=L*Real.sqrt n^3*p^4 := by
    dsimp only [ζ]
    rw [hH]
    dsimp [h]
    rw [div_mul_eq_mul_div₀,div_mul_eq_mul_div₀]
    apply (div_eq_iff (mul_ne_zero hS.ne' hp0)).mpr
    calc
      _ = L*p^5*n^2 := by ring
      _ = L*p^5*Real.sqrt n^4 := by rw [show Real.sqrt n^4=n^2 by rw [show Real.sqrt n^4=(Real.sqrt n^2)^2 by ring,hs]]
      _ = _ := by ring
  have hSqrt : Real.sqrt (L*Real.sqrt n^3*p^4)=Real.sqrt L*Real.sqrt n*Real.sqrt (Real.sqrt n)*p^2 := by
    rw [show Real.sqrt n^3=(Real.sqrt n)^2*Real.sqrt n by ring]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hL,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hS.le,show p^4=(p^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
    ring
  rw [hInside,hSqrt]
  dsimp [h,d]
  apply (div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hn0 (mul_ne_zero hn0 hp0)) (mul_ne_zero hn0 (pow_ne_zero _ hp0)))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn0) hU.ne') hp0)).mpr
  calc
    _ = Real.sqrt L*n^2*p^3*(Real.sqrt n*(Real.sqrt (Real.sqrt n))^2) := by ring
    _ = _ := by rw [hu,←pow_two,hs]; ring

theorem degree_gate_sharp_inventory_harmonic (N m₀ C L : ℝ) (R : ℕ)
    (hN : 0<N) (hMass : 0<m₀-3*(R:ℝ)) (hC : 0≤C) :
    let p := fun i : ℕ=>(m₀-3*(i:ℝ))/N^2
    (∑ i∈Finset.range R,C*Real.sqrt L/(N^2*Real.sqrt (Real.sqrt N)*p i)) ≤
      (C*Real.sqrt L/Real.sqrt (Real.sqrt N))*((Real.log m₀-Real.log (m₀-3*(R:ℝ)))/3) := by
  intro p
  let w := C*Real.sqrt L/Real.sqrt (Real.sqrt N)
  have hU : 0<Real.sqrt (Real.sqrt N) := by positivity
  have hEq (i : ℕ) (hi : i∈Finset.range R) :
      C*Real.sqrt L/(N^2*Real.sqrt (Real.sqrt N)*p i)=w*(1/(m₀-3*(i:ℝ))) := by
    have hI : (i:ℝ)≤R := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hM : 0<m₀-3*(i:ℝ) := by linarith
    dsimp [p,w]
    field_simp [hN.ne',hU.ne',hM.ne']

  rw [Finset.sum_congr rfl hEq,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (bflNoise_harmonic_mass m₀ R hMass) (by dsimp [w]; positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
