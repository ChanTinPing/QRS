module

public import TrueFourCycleEffectiveMeetingMatrixRecovered
public import TrueFourCycleEffectiveOutputLedger
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset Matrix
open scoped BigOperators
noncomputable section

/-- The long-arm mixed-time kernel is integrated with each pair fixed,
then restricted to the physical closing support. The occupied anchor
size N cancels its flat-entry denominator before the final summation. -/
theorem effective_mixed_closed_anchor_integral {V X : Type*} [Fintype V]
    [MeasurableSpace X] (μ : Measure X)
    (A C B : X→Matrix V V ℝ) (w : X→ℝ) (J : Finset (V×V))
    {N d p q : ℝ} (hN : 0<N) (hp : 0≤p) (hq : 0≤q)
    (hw : ∀ t,0≤w t) (hwInt : Integrable w μ)
    (hJ : (J.card:ℝ)≤N*d)
    (hInt : ∀ e∈J,Integrable (fun t=>(A t*C t*B t) e.1 e.2) μ)
    (hBound : ∀ᵐ t ∂μ,
      ((∀ i j,|A t i j|≤q/N) ∧ (∀ j,∑ i,|C t i j|≤w t) ∧
        (∀ j,∑ i,|B t i j|≤p)) ∨
      ((∀ i,∑ j,|A t i j|≤p) ∧ (∀ i,∑ j,|C t i j|≤w t) ∧
        (∀ i j,|B t i j|≤q/N))) :
    (∑ e∈J,|∫ t,(A t*C t*B t) e.1 e.2 ∂μ|) ≤
      (p*q)*(∫ t,w t ∂μ)*d := by
  have hW : 0≤(∫ t,w t ∂μ) := integral_nonneg hw
  apply effective_closing_support_cancels_flat J
    (fun e=>∫ t,(A t*C t*B t) e.1 e.2 ∂μ) hN (mul_nonneg (mul_nonneg hp hq) hW) hJ
  intro e he
  have H : ∀ᵐ t ∂μ, ‖(A t*C t*B t) e.1 e.2‖ ≤ (p*(q/N))*w t := by
    filter_upwards [hBound] with t ht
    rw [Real.norm_eq_abs]
    exact effective_resolved_meeting_entry_recovered (A t) (C t) (B t)
      (div_nonneg hq hN.le) (hw t) ht e.1 e.2
  calc
    _ ≤ ∫ t, ‖(A t*C t*B t) e.1 e.2‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun t=>(A t*C t*B t) e.1 e.2)
    _ ≤ ∫ t, (p*(q/N))*w t ∂μ := integral_mono_ae (hInt e he).norm (hwInt.const_mul _) H
    _ = _ := by rw [integral_const_mul]; ring

#print axioms effective_mixed_closed_anchor_integral
end
end JSP960.TrueFourCycle
