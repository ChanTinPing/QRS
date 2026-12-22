module

public import TrueFourCycleEffectiveSignedResourceProxyTetraTailClamp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

/-- A finite-law survival tail is continuous precisely where the moving
threshold encounters no atom; no assertion about other thresholds or
the detached sentinel is made. -/
theorem effective_life_tail_continuous_at_no_atom
    (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (h : μ ({t}:Set ℝ)=0) :
    ContinuousAt (offLifetimeTail μ) t := by
  let F (s x : ℝ) := if s<x then (1:ℝ) else 0
  have hF s : Measurable (F s) :=
    measurable_const.piecewise measurableSet_Ioi measurable_const
  have hE s : (∫ x,F s x ∂μ)=offLifetimeTail μ s := by
    have H : F s=(Ioi s).indicator (fun _=>(1:ℝ)) := by
      funext x
      simp [F,Set.indicator]
    rw [H,MeasureTheory.integral_indicator measurableSet_Ioi]
    simp [offLifetimeTail,Measure.real]
  rw [show offLifetimeTail μ = (fun s=>∫ x,F s x ∂μ) from funext (fun s=>(hE s).symm)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _=>(1:ℝ))
    (Filter.Eventually.of_forall (fun s=>(hF s).aestronglyMeasurable)) ?_
    (integrable_const _) ?_
  · exact Filter.Eventually.of_forall (fun s=>Filter.Eventually.of_forall (fun x=>by
      unfold F
      split <;> norm_num))
  · have hne : ∀ᵐ x ∂μ,x≠t := Filter.eventually_iff_exists_mem.mpr
      ⟨({t}:Set ℝ)ᶜ,compl_mem_ae_iff.mpr h,fun _ hx=>hx⟩
    filter_upwards [hne] with x hxt
    have H : ∀ᶠ s in 𝓝 t,F s x=F t x := by
      rcases lt_or_gt_of_ne hxt with hx|hx
      · filter_upwards [Ioi_mem_nhds hx] with s hs
        have hs' : x<s := hs
        simp [F,not_lt.mpr hs'.le,not_lt.mpr hx.le]
      · filter_upwards [Iio_mem_nhds hx] with s hs
        have hs' : s<x := hs
        simp [F,hs',hx]
    exact tendsto_const_nhds.congr' (H.mono (fun _ h=>h.symm))

#print axioms effective_life_tail_continuous_at_no_atom
end
end JSP960.TrueFourCycle

