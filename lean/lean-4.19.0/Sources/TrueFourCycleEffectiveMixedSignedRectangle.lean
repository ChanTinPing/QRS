module

public import TrueFourCycleEffectiveMixedEnvelopeClosure
public import TrueFourCycleEffectiveMixedSignedScalar
public import TrueFourCycleEffectiveMixedScalarRecovered
import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset Matrix
open scoped BigOperators
noncomputable section

def effectiveMixedPhaseMeasure (a b : ℝ) : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioc 0 a)).prod (volume.restrict (Ioc 0 b))

theorem effective_mixed_phase_fubini {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (f : ℝ×ℝ→ℝ) (h : Integrable f (effectiveMixedPhaseMeasure a b)) :
    (∫ z,f z ∂effectiveMixedPhaseMeasure a b)=
      ∫ x in (0:ℝ)..a,∫ y in (0:ℝ)..b,f (x,y) := by
  unfold effectiveMixedPhaseMeasure at h ⊢
  rw [integral_prod f h]
  simp only [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hb]

theorem effective_continuous_integrable_mixed_phase (a b : ℝ) (f : ℝ×ℝ→ℝ)
    (h : Continuous f) : Integrable f (effectiveMixedPhaseMeasure a b) := by
  rw [effectiveMixedPhaseMeasure,Measure.prod_restrict]
  have hi : IntegrableOn f (Icc 0 a ×ˢ Icc 0 b) ((volume : Measure ℝ).prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) h.continuousOn
  exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem effective_mixed_phase_support (a b : ℝ) :
    ∀ᵐ t ∂effectiveMixedPhaseMeasure a b,t∈Ioc 0 a ×ˢ Ioc 0 b := by
  rw [effectiveMixedPhaseMeasure,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

/-- The genuine mixed horizon is (a,b), not the global final horizon S.
This keeps the exp(U) signed time factor separate from normalization by
the anchor link size and the physical number of closing positions. -/
theorem effective_mixed_closed_signed_vertex_rect {V : Type*} [Fintype V]
    (a b U : ℝ) (ha : 0≤a) (hb : 0≤b) (hau : a≤U)
    (A C B : (ℝ×ℝ)→Matrix V V ℝ) (J : Finset (V×V))
    {N d p q : ℝ} (hN : 0<N) (hp : 0≤p) (hq : 0≤q) (hd : 0≤d)
    (hJ : (J.card:ℝ)≤N*d)
    (hInt : ∀ e∈J,Integrable (fun t=>(A t*C t*B t) e.1 e.2) (effectiveMixedPhaseMeasure a b))
    (hBound : ∀ᵐ t ∂effectiveMixedPhaseMeasure a b,
      ((∀ i j,|A t i j|≤q/N) ∧ (∀ j,∑ i,|C t i j|≤Real.exp (min t.1 t.2)) ∧
        (∀ j,∑ i,|B t i j|≤p)) ∨
      ((∀ i,∑ j,|A t i j|≤p) ∧ (∀ i,∑ j,|C t i j|≤Real.exp (min t.1 t.2)) ∧
        (∀ i j,|B t i j|≤q/N))) :
    (∑ e∈J,|∫ z,(A z*C z*B z) e.1 e.2 ∂effectiveMixedPhaseMeasure a b|) ≤
      (p*q)*(a*b*Real.exp U)*d := by
  have hTime : Integrable (fun z : ℝ×ℝ=>Real.exp (min z.1 z.2)) (effectiveMixedPhaseMeasure a b) :=
    effective_continuous_integrable_mixed_phase a b _ (by fun_prop)
  have ht := effective_mixed_closed_anchor_integral (effectiveMixedPhaseMeasure a b)
    A C B (fun z=>Real.exp (min z.1 z.2)) J hN hp hq (fun _=>(Real.exp_pos _).le) hTime hJ hInt hBound
  refine ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp hq)) hd)
  rw [effective_mixed_phase_fubini ha hb _ hTime]
  exact effective_mixed_signed_vertex_scalar ha hb hau

#print axioms effective_mixed_closed_signed_vertex_rect
end
end JSP960.TrueFourCycle
