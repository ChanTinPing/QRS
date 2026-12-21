module

public import SATEnergyPoissonLastClause
public import Response.SAT.Poisson
@[expose] public section

/-!
# The removed-slot background is an ordinary Poisson mixture

The background contains arbitrary independent off-list data (the other
sign, shared root labels, etc.). Its state is a measurable function of
those data and the remaining ordered list. A particular old tag is not
selected under a success-biased law.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open MeasureTheory Filter Response.SATModel

variable {A E : Type*} {Ω : Type} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure A) [IsProbabilityMeasure ν] (η : Measure E) [IsProbabilityMeasure η]

def remainingLaw (off : ∀ k, ((Fin k → A) × E) → Ω) (k : ℕ) : ProbabilityMeasure Ω :=
  ProbabilityMeasure.map (⟨(piReport ν k).prod η, inferInstance⟩ : ProbabilityMeasure _) (off k)

def measuredSlotKernel (off : ∀ k, ((Fin k → A) × E) → Ω)
    (F : Ω × A → ℝ) (k : ℕ) (p : A × (Fin k → A)) :=
  ∫ e,F (off k (p.2,e),p.1) ∂η

private theorem measured_bounded {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hm : Measurable f) {M : ℝ}
    (hb : ∀ x, f x ∈ Set.Icc 0 M) : Integrable f μ :=
  (integrable_const M).mono' hm.aestronglyMeasurable (Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2))

private theorem avg_mem {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hm : Measurable f) {M : ℝ} (hb : ∀ x, f x ∈ Set.Icc 0 M) :
    (∫ x, f x ∂μ) ∈ Set.Icc 0 M := by
  exact ⟨integral_nonneg (fun x => (hb x).1),
    (integral_mono (measured_bounded μ hm hb) (integrable_const M) (fun x => (hb x).2)).trans_eq (by simp)⟩

theorem integrable_slot_kernel (off : ∀ k, ((Fin k → A) × E) → Ω)
    (hOff : ∀ k, Measurable (off k)) (F : Ω × A → ℝ) (hF : Measurable F) {M : ℝ}
    (hB : ∀ p, F p ∈ Set.Icc 0 M) (k : ℕ) :
    Integrable (measuredSlotKernel η off F k) (ν.prod (piReport ν k)) := by
  have hq (p : A × (Fin k → A)) :
      Measurable (fun e => F (off k (p.2,e),p.1)) :=
    hF.comp (((hOff k).comp (measurable_const.prodMk measurable_id)).prodMk measurable_const)
  have hker : Measurable (measuredSlotKernel η off F k) := by
    have hm : Measurable (fun p : (A × (Fin k → A)) × E => F (off k (p.1.2,p.2),p.1.1)) :=
      hF.comp (((hOff k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_fst.comp measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  exact measured_bounded (ν.prod (piReport ν k)) hker (fun p => avg_mem η (hq p) (fun _ => hB _))

def rootFromList (off : ∀ k, ((Fin k → A) × E) → Ω) (h : Ω → ℝ) (k : ℕ) (a : Fin k → A) :=
  ∫ e,h (off k (a,e)) ∂η

theorem rootFromList_integrable (off : ∀ k, ((Fin k → A) × E) → Ω)
    (hOff : ∀ k, Measurable (off k)) (h : Ω → ℝ) (hh : Measurable h) {M : ℝ}
    (hm : ∀ s, h s ∈ Set.Icc 0 M) (k : ℕ) :
    Integrable (rootFromList η off h k) (piReport ν k) := by
  have hf := hh.comp (hOff k)
  exact measured_bounded (piReport ν k) hf.stronglyMeasurable.integral_prod_right'.measurable
    (fun a => avg_mem η (hf.comp (measurable_const.prodMk measurable_id)) (fun e => hm (off k (a,e))))

theorem rootFromList_sum (off : ∀ k, ((Fin k → A) × E) → Ω)
    (hOff : ∀ k, Measurable (off k)) (h : Ω → ℝ) (hh : Measurable h) {M : ℝ}
    (hm : ∀ s, h s ∈ Set.Icc 0 M) {rate : ℝ} (hr : 0 ≤ rate) :
    HasSum (fun k => poissonWeight rate k * ∫ a,rootFromList η off h k a ∂piReport ν k)
      (∫ s,h s ∂(Response.SAT.poissonMix rate (remainingLaw ν η off)).toMeasure) := by
  have hi := measured_bounded (Response.SAT.poissonMix rate (remainingLaw ν η off)).toMeasure hh hm
  refine (Response.SAT.poisson_sum rate (remainingLaw ν η off) hi).congr_fun (fun k => ?_)
  rw [max_eq_left hr]
  change poissonWeight rate k * (∫ a, rootFromList η off h k a ∂piReport ν k) =
    poissonWeight rate k * (∫ s,h s ∂Measure.map (off k) ((piReport ν k).prod η))
  rw [integral_map (hOff k).aemeasurable hh.aestronglyMeasurable]
  have hi' : Integrable (fun p : (Fin k → A) × E => h (off k p)) ((piReport ν k).prod η) :=
    measured_bounded _ (hh.comp (hOff k)) (fun p => hm (off k p))
  exact congrArg (fun z => poissonWeight rate k*z) (integral_prod _ hi').symm

theorem integral_background_mean (off : ∀ k, ((Fin k → A) × E) → Ω)
    (hOff : ∀ k, Measurable (off k)) (F : Ω × A → ℝ) (hF : Measurable F) {M : ℝ}
    (hB : ∀ p, F p ∈ Set.Icc 0 M) (k : ℕ) :
    markedMeasuredMean ν (measuredSlotKernel η off F) k =
      ∫ s, ∫ a,F (s,a) ∂ν ∂(remainingLaw ν η off k).toMeasure := by
  let f := fun p : A × ((Fin k → A) × E) => F (off k p.2,p.1)
  have hfm : Measurable f := hF.comp (((hOff k).comp measurable_snd).prodMk measurable_fst)
  have hfb (p : A × ((Fin k → A) × E)) : f p ∈ Set.Icc 0 M := hB _
  have hfi := measured_bounded (ν.prod ((piReport ν k).prod η)) hfm hfb
  have hsection (a : A) : Measurable (fun p : (Fin k → A) × E => f (a,p)) :=
    hfm.comp (measurable_const.prodMk measurable_id)
  have hker : Measurable (measuredSlotKernel η off F k) := by
    have he : Measurable (fun p : (A × (Fin k → A)) × E => f (p.1.1,(p.1.2,p.2))) := by
      apply hfm.comp
      exact (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact he.stronglyMeasurable.integral_prod_right'.measurable
  have hi := measured_bounded (ν.prod (piReport ν k)) hker
    (fun p => avg_mem η ((hsection p.1).comp (measurable_const.prodMk measurable_id)) (fun e => hfb (p.1,(p.2,e))))
  have hmean : Measurable (fun s : Ω => ∫ a,F (s,a) ∂ν) := hF.stronglyMeasurable.integral_prod_right'.measurable
  calc
    _ = ∫ a,∫ r,∫ e,f (a,(r,e)) ∂η ∂piReport ν k ∂ν := integral_prod _ hi
    _ = ∫ a,∫ p,f (a,p) ∂(piReport ν k).prod η ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun a => (integral_prod _ (measured_bounded
        ((piReport ν k).prod η) (hsection a) (fun p => hfb (a,p)))).symm)
    _ = ∫ p,∫ a,f (a,p) ∂ν ∂(piReport ν k).prod η := integral_integral_swap hfi
    _ = _ := (integral_map (hOff k).aemeasurable hmean.aestronglyMeasurable).symm

theorem mark_removed_poisson_law (off : ∀ k, ((Fin k → A) × E) → Ω)
    (hOff : ∀ k, Measurable (off k)) (F : Ω × A → ℝ) (hF : Measurable F) {M : ℝ}
    (hB : ∀ p, F p ∈ Set.Icc 0 M) {rate : ℝ} (hr : 0 ≤ rate) :
    HasSum (fun k => poissonWeight rate k * markedMeasuredMean ν (measuredSlotKernel η off F) k)
      (∫ s, ∫ a,F (s,a) ∂ν ∂(Response.SAT.poissonMix rate (remainingLaw ν η off)).toMeasure) := by
  have hmean : Measurable (fun s : Ω => ∫ a,F (s,a) ∂ν) := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hi := measured_bounded (Response.SAT.poissonMix rate (remainingLaw ν η off)).toMeasure
    hmean (fun s => avg_mem ν (hF.comp (measurable_const.prodMk measurable_id)) (fun a => hB (s,a)))
  have hs := Response.SAT.poisson_sum rate (remainingLaw ν η off) hi
  refine hs.congr_fun (fun k => ?_)
  rw [integral_background_mean ν η off hOff F hF hB, max_eq_left hr]
  rfl

#print axioms rootFromList_sum
#print axioms integrable_slot_kernel
#print axioms integral_background_mean
#print axioms mark_removed_poisson_law
end Response.SATModel.EnergyBridge
