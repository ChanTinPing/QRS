module

-- Unverified source: actual-to-proxy neutral weighted drift.
public import TrueFourCycleRawProxyShiftDrift
@[expose] public section

/-! Raw forcing errors are measured in physical probability units.
The true passive scalar change contributes C(Δ+G); use its 1/D bound
on Δ and its 3Q² bound on G, without paying a second live-degree
factor for the latter. -/
namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem raw_proxy_neutral_and_error_drift {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (f : T→Fin 3→I) (δ : I→ℝ) (G C E : T→Fin 3→ℝ) (σ : I→Bool)
    {D q : ℝ} (hD : 0<D) (_hq : 0≤q)
    (hDrow : ∀ a,rawProxyWeightedRow f (fun _=>1) a≤2*D)
    (hC₀ : ∀ T i,|C T i|≤D⁻¹) (hC₁ : ∀ T i,|C T i|≤3*q^2) :
    (∑ T,∑ i,-(E T i+C T i*(δ (f T i)+G T i))*triadicSide (σ (f T i)))≤
      2*(∑ a,|δ a|)+3*q^2*(∑ T,∑ i,|G T i|)+(∑ T,∑ i,|E T i|) := by
  have hSign (b : Bool) : |triadicSide b|=1 := by cases b <;> norm_num [triadicSide]
  have hPt (T : T) (i : Fin 3) :
      -(E T i+C T i*(δ (f T i)+G T i))*triadicSide (σ (f T i))≤
      |E T i|+D⁻¹*|δ (f T i)|+3*q^2*|G T i| := by
    calc
      _ ≤ |-(E T i+C T i*(δ (f T i)+G T i))*triadicSide (σ (f T i))| := le_abs_self _
      _ = |E T i+C T i*(δ (f T i)+G T i)| := by rw [abs_mul,abs_neg,hSign,mul_one]
      _ ≤ |E T i|+|C T i*(δ (f T i)+G T i)| := abs_add_le _ _
      _ ≤ |E T i|+(|C T i| * |δ (f T i)|+|C T i| * |G T i|) := by
        rw [abs_mul,←mul_add]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) _
      _ ≤ |E T i|+(D⁻¹*|δ (f T i)|+3*q^2*|G T i|) := add_le_add_right
        (add_le_add (mul_le_mul_of_nonneg_right (hC₀ T i) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hC₁ T i) (abs_nonneg _))) _
      _ = _ := by ring
  let X := ∑ a,|δ a|
  have hX : (∑ T,∑ i,|δ (f T i)|)≤2*D*X := by
    have h := raw_proxy_weighted_incidence_sum f (fun _=>1) (fun a=>|δ a|)
    simp only [one_mul] at h
    rw [h]
    unfold X
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_right (hDrow a) (abs_nonneg _))
  calc
    _ ≤ ∑ T,∑ i,(|E T i|+D⁻¹*|δ (f T i)|+3*q^2*|G T i|) :=
      Finset.sum_le_sum (fun T _=>Finset.sum_le_sum (fun i _=>hPt T i))
    _ = (∑ T,∑ i,|E T i|)+D⁻¹*(∑ T,∑ i,|δ (f T i)|)+3*q^2*(∑ T,∑ i,|G T i|) := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ (∑ T,∑ i,|E T i|)+D⁻¹*(2*D*X)+3*q^2*(∑ T,∑ i,|G T i|) := by
      gcongr
    _ = _ := by
      have h : D⁻¹*(2*D*X)=2*X := by field_simp [hD.ne']
      rw [h]
      unfold X
      ring

#print axioms raw_proxy_neutral_and_error_drift
end
end JSP960.TrueFourCycle
