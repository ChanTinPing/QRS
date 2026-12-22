module

public import TrueFourCycleIndependentOffFreshDeepActualSpokeSpectral
public import TrueFourCycleIndependentOffFreshFlatPowerPhysicalInput
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle
open scoped Classical BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One-sided spectral upper bounds are not enough for a clock
replacement. The fixed mixed power is two-sided relative and
its error is propagated through the actual row sums over the
finite required horizon. -/
theorem off_fresh_link_relative_propagate_finite
    (B : Matrix I I ℝ) (D ε η : ℝ) (hD : 0<D)
    (hε : 0≤ε) (hη : 0≤η) (hη1 : η≤1)
    (s m R : ℕ) (hsm : s ≤ m) (hmR : m ≤ R)
    (hP : ∀ t x y,0≤(B^t) x y)
    (hRow : ∀ t≤R,∀ x,|(∑ y,(B^t) x y)-1|≤ε)
    (hFixed : ∀ x y, |(B^s) x y-D⁻¹|≤η/D) (x y : I) :
    |(B^m) x y-D⁻¹|≤(ε+η+ε*η)/D := by
  let t := m-s
  have ht : t+s=m := Nat.sub_add_cancel hsm
  have hComp : (∑ z,(B^t) x z*(B^s) z y)=(B^m) x y := by
    rw [←ht,pow_add,Matrix.mul_apply]
  have hLo (z : I) : (1-η)/D≤(B^s) z y := by
    have h := (abs_le.mp (hFixed z y)).1
    rw [sub_div,one_div]
    linarith only [h]
  have hHi (z : I) : (B^s) z y≤(1+η)/D := by
    have h := (abs_le.mp (hFixed z y)).2
    rw [add_div,one_div]
    linarith only [h]
  have hRow' := abs_le.mp (hRow t (le_trans (Nat.sub_le _ _) hmR) x)
  have hPowers := off_fresh_frozen_link_long_propagation (fun j=>B^j) t s x y
    ((1-η)/D) ((1+η)/D) (1-ε) (1+ε)
    (div_nonneg (sub_nonneg.mpr hη1) hD.le) (by positivity) hP
    (by linarith only [hRow'.1]) (by linarith only [hRow'.2]) hLo hHi
    (hComp.trans (congrArg (fun j : ℕ=>(B^j) x y) ht.symm))
  rw [ht] at hPowers
  apply abs_le.mpr
  constructor
  · have hA : -((ε+η+ε*η)/D) ≤ (1-η)/D*(1-ε)-D⁻¹ := by
      apply (mul_le_mul_iff_left₀ hD).mp
      field_simp [hD.ne']
      nlinarith only [mul_nonneg hε hη]
    exact hA.trans (sub_le_sub_right hPowers.1 _)
  · have hA : (1+η)/D*(1+ε)-D⁻¹=(ε+η+ε*η)/D := by field_simp [hD.ne']; ring
    exact (sub_le_sub_right hPowers.2 _).trans_eq hA

/-- Short positive powers pay the actual initial link entry (one
edge costs 1/h); only their remaining row mass may grow. -/
theorem off_fresh_link_short_power_finite
    (B : Matrix I I ℝ) (h Rb : ℝ) (hh : 0<h) (R : ℕ)
    (hP : ∀ t x y,0≤(B^t) x y) (hFirst : ∀ x y,B x y≤h⁻¹)
    (hRow : ∀ t≤R,∀ x,(∑ y,(B^t) x y)≤Rb) :
    ∀ t,0<t → t≤R →∀ x y,(B^t) x y≤Rb/h := by
  intro t ht hTR x y
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [pow_succ,Matrix.mul_apply]
  calc
    _ ≤ ∑ z,(B^j) x z*h⁻¹ := Finset.sum_le_sum
      (fun z _=>mul_le_mul_of_nonneg_left (hFirst z y) (hP _ _ _))
    _ = (∑ z,(B^j) x z)*h⁻¹ := by rw [Finset.sum_mul]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hRow j (by omega) x) (inv_nonneg.mpr hh.le)

#print axioms off_fresh_link_relative_propagate_finite
#print axioms off_fresh_link_short_power_finite
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
