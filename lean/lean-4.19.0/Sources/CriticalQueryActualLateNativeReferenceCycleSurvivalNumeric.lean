module

public import CriticalQueryActualLateNativeReferenceCycleIntensity
public import CriticalQueryReferenceVetoSparseNumeric
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem reference_cycle_second_log_cost (r : ℕ) (hr : 2≤r) (q : ℝ)
    (hq : 0≤q) (hc : (r:ℝ)*q≤1) :
    (∑ A∈referenceAllCycleMaskFamily r,(q^A.card)^2/(1-q^A.card))≤2/(r:ℝ)^2 := by
  let R : ℝ := r
  have hR : 2≤R := by unfold R; exact_mod_cast hr
  have hR' : 0<R := by linarith
  have hq2 : q≤1/2 := by
    have h := mul_le_mul_of_nonneg_right hR hq
    linarith only [h,hc]
  have hq1 : q≤1 := by linarith
  have hq3 : q^3≤1/8 := by
    have h := pow_le_pow_left₀ hq hq2 3
    norm_num at h
    exact h
  have hJ (A) (hA : A∈referenceAllCycleMaskFamily r) :
      (q^A.card)^2/(1-q^A.card)≤(2*q^3)*q^A.card := by
    let u := q^A.card
    have hu : 0≤u := by positivity
    have hug : u≤q^3 := pow_le_pow_of_le_one hq hq1 (reference_all_cycle_mask_length A hA)
    have hm : u≤1/8 := hug.trans hq3
    have hu1 : 0<1-u := by linarith
    change u^2/(1-u)≤(2*q^3)*u
    apply (div_le_iff₀ hu1).mpr
    have hL := mul_le_mul_of_nonneg_right hug hu
    have hH := mul_le_mul_of_nonneg_left (show 1≤2*(1-u) by linarith) (mul_nonneg (pow_nonneg hq 3) hu)
    nlinarith only [hL,hH]
  have hc3 : R^3*q^3≤1 := by rw [←mul_pow]; exact pow_le_one₀ (by positivity) hc
  calc
    _≤∑ A∈referenceAllCycleMaskFamily r,(2*q^3)*q^A.card := sum_le_sum hJ
    _=(2*q^3)*(∑ A∈referenceAllCycleMaskFamily r,q^A.card) := (mul_sum ..).symm
    _≤(2*q^3)*R := mul_le_mul_of_nonneg_left (reference_cycle_intensity_linear_upper r q hq hc) (by positivity)
    _≤2/(r:ℝ)^2 := by
      change (2*q^3)*R≤2/R^2
      apply (le_div_iff₀ (by positivity : 0<R^2)).mpr
      nlinarith only [hc3]

theorem reference_forest_raw_exp_lower (r : ℕ) (hr : 2≤r) (q : ℝ)
    (hq : 0≤q) (h1 : q<1) (hc : (r:ℝ)*q<1) :
    let c := (r:ℝ)*q
    Real.exp (Real.log (1-c)/2+c/2+c^2/4-2/(r:ℝ)^2)≤
      eventProb (bitField (E:=Finset (Fin r)) q hq h1.le)
        (fun x=>(referenceRosterGraph (univ : Finset (Fin r)) x).IsAcyclic) := by
  have hI := reference_cycle_intensity_log_upper r hr q hq hc
  have hJ := reference_cycle_second_log_cost r hr q hq hc.le
  apply le_trans ?_ (reference_all_cycle_absence_exponential r q hq h1)
  apply Real.exp_le_exp.mpr
  dsimp only
  linarith only [hI,hJ]

#print axioms reference_forest_raw_exp_lower
end
end JSP960.CriticalQuery.FixedSample
