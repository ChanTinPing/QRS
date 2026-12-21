module

public import TrueFourCycleEffectiveMixedSignedRectangle
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset Matrix
open scoped BigOperators
noncomputable section

theorem effective_mixed_closed_unsigned_vertex_rect {V : Type*} [Fintype V]
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (A C B : (ℝ×ℝ)→Matrix V V ℝ) (J : Finset (V×V))
    {N d p q : ℝ} (hN : 0<N) (hp : 0≤p) (hq : 0≤q) (hd : 0≤d)
    (hJ : (J.card:ℝ)≤N*d)
    (hInt : ∀ e∈J,Integrable (fun t=>(A t*C t*B t) e.1 e.2) (effectiveMixedPhaseMeasure a b))
    (hBound : let w (t : ℝ×ℝ) := Real.exp ((a-t.1)+(b-t.2)+min t.1 t.2); ∀ᵐ t ∂effectiveMixedPhaseMeasure a b,
      ((∀ i j,|A t i j|≤q/N) ∧ (∀ j,∑ i,|C t i j|≤w t) ∧ (∀ j,∑ i,|B t i j|≤p)) ∨
      ((∀ i,∑ j,|A t i j|≤p) ∧ (∀ i,∑ j,|C t i j|≤w t) ∧ (∀ i j,|B t i j|≤q/N))) :
    (∑ e∈J,|∫ z,(A z*C z*B z) e.1 e.2 ∂effectiveMixedPhaseMeasure a b|) ≤
      (p*q)*(4*Real.exp (a+b))*d := by
  let w (t : ℝ×ℝ) := Real.exp ((a-t.1)+(b-t.2)+min t.1 t.2)
  have hTime : Integrable w (effectiveMixedPhaseMeasure a b) :=
    effective_continuous_integrable_mixed_phase a b _ (by unfold w; fun_prop)
  have ht := effective_mixed_closed_anchor_integral (effectiveMixedPhaseMeasure a b)
    A C B w J hN hp hq (fun _=>(Real.exp_pos _).le) hTime hJ hInt hBound
  refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp hq)) hd)
  rw [effective_mixed_phase_fubini ha hb _ hTime]
  exact effective_unsigned_vertex_envelope_recovered ha hb

def effectiveSharedPhaseMeasure (m : ℝ) : Measure ℝ := volume.restrict (Ioc 0 m)

theorem effective_mixed_closed_signed_single_factor {V : Type*} [Fintype V]
    (m U : ℝ) (hm : 0 ≤ m) (hmu : m≤U)
    (A C B : ℝ→Matrix V V ℝ) (J : Finset (V×V))
    {N d p q : ℝ} (hN : 0<N) (hp : 0≤p) (hq : 0≤q) (hd : 0≤d)
    (hJ : (J.card:ℝ)≤N*d)
    (hInt : ∀ e∈J,Integrable (fun t=>(A t*C t*B t) e.1 e.2) (effectiveSharedPhaseMeasure m))
    (hBound : ∀ᵐ t ∂effectiveSharedPhaseMeasure m,
      ((∀ i j,|A t i j|≤q/N) ∧ (∀ j,∑ i,|C t i j|≤Real.exp t) ∧ (∀ j,∑ i,|B t i j|≤p)) ∨
      ((∀ i,∑ j,|A t i j|≤p) ∧ (∀ i,∑ j,|C t i j|≤Real.exp t) ∧ (∀ i j,|B t i j|≤q/N))) :
    (∑ e∈J,|∫ z,(A z*C z*B z) e.1 e.2 ∂effectiveSharedPhaseMeasure m|) ≤
      (p*q)*(Real.exp U)*d := by
  have hTime : Integrable Real.exp (effectiveSharedPhaseMeasure m) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hm).mp
      (Real.continuous_exp.intervalIntegrable _ _)
  have ht := effective_mixed_closed_anchor_integral (effectiveSharedPhaseMeasure m)
    A C B Real.exp J hN hp hq (fun _=>(Real.exp_pos _).le) hTime hJ hInt hBound
  refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp hq)) hd)
  rw [effectiveSharedPhaseMeasure,←intervalIntegral.integral_of_le hm]
  exact effective_mixed_signed_factor_scalar hmu

#print axioms effective_mixed_closed_unsigned_vertex_rect
#print axioms effective_mixed_closed_signed_single_factor
end
end JSP960.TrueFourCycle
