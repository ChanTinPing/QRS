module

public import TrueFourCycleIndependentOffFreshFamilyAbsoluteEnvelope
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- For true short returns one only needs a one-sided stopped
positive-template budget. The deterministic fresh-neighbour cap
is taken after counting the local configurations. No independence
between a wheel and an eligible type is assumed. -/
theorem off_fresh_short_expected_wheel_price
    {I : Type*} (S : Finset I) (W w : I→ℝ) (N p H : ℝ)
    (v e : ℕ) (_hN : 0≤N) (hp : 0≤p) (hH : 0≤H)
    (hCard : (S.card:ℝ)≤N^v)
    (hSpread : ∀ i∈S,0≤W i ∧ W i≤p^e)
    (hFresh : ∀ i∈S,0≤w i ∧ w i≤H) :
    (∑ i∈S,w i*W i)≤H*(N^v*p^e) := by
  calc
    _ ≤ ∑ i∈S,H*p^e := Finset.sum_le_sum (fun i hi=>
      mul_le_mul (hFresh i hi).2 (hSpread i hi).2 (hSpread i hi).1 hH)
    _ = H*((S.card:ℝ)*p^e) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hCard (pow_nonneg hp _)) hH

/-- The two actual short local template exponents: wheel with m
rim vertices or the initial-parent augmentation with one extra
vertex and two edges. Both simplify before the gate tip is counted. -/
theorem off_fresh_short_wheel_scale (N p h : ℝ) (m : ℕ)
    (hh : h=N*p^2) :
    N^(m+1)*p^(2*m)=N*h^m ∧
      N^(m+2)*p^(2*(m+1))=N*h^(m+1) := by
  subst h
  constructor
  · rw [pow_succ,pow_mul,mul_pow]
    ring
  · rw [show m+2=(m+1)+1 by omega,pow_succ,pow_mul,mul_pow]
    ring

#print axioms off_fresh_short_expected_wheel_price
#print axioms off_fresh_short_wheel_scale
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
