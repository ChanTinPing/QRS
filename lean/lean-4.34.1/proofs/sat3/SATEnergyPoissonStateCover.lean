module

public import SATEnergyPoissonBackground
@[expose] public section

/-!
# True last-clause bound on a Poisson state with the same extra randomness

At all deletions, the extra data are literally the same e. They may
contain the other-sign list, own proposal/tie bits or off-list
environment. Each term can be integrated against that one law before
the marked-slot formula; no conditional independence of processed
histories is used.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open MeasureTheory Filter Response.SATModel Finset

variable {A E : Type*} {Ω : Type} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure A) [IsProbabilityMeasure ν] (η : Measure E) [IsProbabilityMeasure η]

private theorem integralBound {f : E → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ e, f e ∈ Set.Icc 0 M) : Integrable f η :=
  (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall (fun e => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb e).1]
    exact (hb e).2))

theorem actual_poisson_state_cover
    (off : ∀ k, ((Fin k → A) × E) → Ω) (hOff : ∀ k, Measurable (off k))
    (g p : Ω → ℝ) (F : Ω × A → ℝ) (hg : Measurable g) (hp : Measurable p) (hF : Measurable F)
    {Mg Mp MF : ℝ} (hBg : ∀ s, g s ∈ Set.Icc 0 Mg)
    (hBp : ∀ s, p s ∈ Set.Icc 0 Mp) (hBF : ∀ z, F z ∈ Set.Icc 0 MF)
    {rate : ℝ} (hr : 0 ≤ rate)
    (cover : ∀ k (a : Fin k → A) e, g (off k (a,e)) ≤ p (off k (a,e)) +
      conditionalListMark (fun j z => F (off j (z.2,e),z.1)) k a) :
    let P := (Response.SAT.poissonMix rate (remainingLaw ν η off)).toMeasure
    (∫ s,g s ∂P) ≤ (∫ s,p s ∂P) + rate*(∫ s,∫ a,F (s,a) ∂ν ∂P) := by
  have hpoint (k : ℕ) (a : Fin k → A) :
      rootFromList η off g k a ≤ rootFromList η off p k a+
        conditionalListMark (measuredSlotKernel η off F) k a := by
    have im : Measurable (fun e => off k (a,e)) := (hOff k).comp (measurable_const.prodMk measurable_id)
    have iG : Integrable (fun e => g (off k (a,e))) η := integralBound η (hg.comp im) (fun e => hBg (off k (a,e)))
    have iP : Integrable (fun e => p (off k (a,e))) η := integralBound η (hp.comp im) (fun e => hBp (off k (a,e)))
    have hm : Integrable (fun e => conditionalListMark (fun j z => F (off j (z.2,e),z.1)) k a) η := by
      cases k with
      | zero => exact integrable_const 0
      | succ j =>
        exact integrable_finsetSum _ (fun i _ => integralBound η
          (hF.comp (((hOff j).comp (measurable_const.prodMk measurable_id)).prodMk measurable_const))
          (fun _ => hBF _))
    have heq : (∫ e, conditionalListMark (fun j z => F (off j (z.2,e),z.1)) k a ∂η) =
        conditionalListMark (measuredSlotKernel η off F) k a := by
      cases k with
      | zero => simp [conditionalListMark]
      | succ j =>
        change (∫ e,∑ i : Fin (j+1),F (off j (Fin.removeNth i a,e),a i) ∂η) = _
        have iM (i : Fin (j+1)) : Integrable (fun e => F (off j (Fin.removeNth i a,e),a i)) η :=
          integralBound η (hF.comp (((hOff j).comp (measurable_const.prodMk measurable_id)).prodMk measurable_const))
            (fun _ => hBF _)
        exact integral_finsetSum _ (fun i _ => iM i)
    unfold rootFromList
    rw [← heq,← integral_add iP hm]
    exact integral_mono iG (iP.add hm) (cover k a)
  exact actual_poisson_last_clause ν (measuredSlotKernel η off F) (rootFromList η off g) (rootFromList η off p)
    hr (rootFromList_integrable ν η off hOff g hg hBg) (rootFromList_integrable ν η off hOff p hp hBp)
    (integrable_slot_kernel ν η off hOff F hF hBF) hpoint
    (rootFromList_sum ν η off hOff g hg hBg hr) (rootFromList_sum ν η off hOff p hp hBp hr)
    (mark_removed_poisson_law ν η off hOff F hF hBF hr)

#print axioms actual_poisson_state_cover
end Response.SATModel.EnergyBridge
