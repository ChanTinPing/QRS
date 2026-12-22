module

public import TrueFourCycleEffectiveOccupiedClosureIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveOrderedPayload {k : ℕ} (μ : Fin k→Measure ℝ) (a b : ℝ)
    (f : (Fin k→ℝ)→ℝ) : ℝ :=
  ∫ x, if EffectiveOrderedMarkWindow x k a b then f x else 0 ∂Measure.pi μ

/-- Conditioning on the first chronological mark leaves a smaller
ordered window. Unlike a product-weight lemma, the payload here may
include an arbitrary signed lower-horizon propagator. -/
theorem effective_ordered_payload_cons {k : ℕ}
    (μ : Fin (k+1)→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (f : (Fin (k+1)→ℝ)→ℝ) (a b : ℝ)
    (hI : Integrable (fun x=>if EffectiveOrderedMarkWindow x (k+1) a b then f x else 0) (Measure.pi μ)) :
    effectiveOrderedPayload μ a b f =
      ∫ z,if a<z ∧ z<b then
        effectiveOrderedPayload (fun i : Fin k=>μ i.succ) a z (fun xs=>f (Fin.cons z xs))
        else 0 ∂μ 0 := by
  let M := fun x : Fin (k+1)→ℝ=>if EffectiveOrderedMarkWindow x (k+1) a b then f x else 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1)=>ℝ) 0
  have hPres := measurePreserving_piFinSuccAbove μ (0 : Fin (k+1))
  rw [Fin.succAbove_zero] at hPres
  let μ' := Measure.pi (fun i : Fin k=>μ i.succ)
  have hI' : Integrable (M ∘ e.symm) ((μ 0).prod μ') :=
    (hPres.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hI
  change (∫ x,M x ∂Measure.pi μ)=_
  rw [←(hPres.symm e).integral_comp' M]
  change (∫ x,(M ∘ e.symm) x ∂(μ 0).prod μ')=_
  rw [integral_prod _ hI']
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with z
  have hh (xs : Fin k→ℝ) : e.symm (z,xs)=Fin.cons z xs := by
    funext j
    refine Fin.cases ?_ (fun j'=>?_) j
    · rfl
    · change Fin.insertNth (α:=fun _ : Fin (k+1)=>ℝ) 0 z xs j'.succ=xs j'
      simpa only [Fin.succAbove_zero] using (Fin.insertNth_apply_succAbove (α:=fun _ : Fin (k+1)=>ℝ) 0 z xs j')
  change (∫ xs,M (e.symm (z,xs)) ∂μ')=_
  simp_rw [hh]
  by_cases h1 : a<z ∧ z<b
  · simp only [h1,ite_true,M,effective_ordered_arm_window_cons,true_and,effectiveOrderedPayload]
    rfl
  · have hh' (xs : Fin k→ℝ) :
        ¬EffectiveOrderedMarkWindow (Fin.cons z xs) (k+1) a b :=
      fun h=>h1 ⟨(effective_ordered_arm_window_cons z xs a b).mp h |>.1,
        (effective_ordered_arm_window_cons z xs a b).mp h |>.2.1⟩
    simp only [M,hh',ite_false,ite_eq_right h1,MeasureTheory.integral_zero]

theorem effective_ordered_phase_payload_cons {k : ℕ} {S a b : ℝ}
    (ha : 0≤a) (hab : a≤b) (hb : b≤S) (f : (Fin (k+1)→ℝ)→ℝ)
    (hI : Integrable (fun x=>if EffectiveOrderedMarkWindow x (k+1) a b then f x else 0)
      (Measure.pi fun _ : Fin (k+1)=>volume.restrict (Icc (0:ℝ) S))) :
    effectiveOrderedPayload (fun _ : Fin (k+1)=>volume.restrict (Icc (0:ℝ) S)) a b f =
      ∫ z in a..b,
        effectiveOrderedPayload (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) a z
          (fun xs=>f (Fin.cons z xs)) := by
  rw [effective_ordered_payload_cons _ f a b hI]
  let w := fun z=>effectiveOrderedPayload (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) a z
    (fun xs=>f (Fin.cons z xs))
  have hFn : (fun z=>if a<z ∧ z<b then w z else 0) = (Ioo a b).indicator w := by
    funext z
    by_cases hz : z∈Ioo a b
    · rw [Set.indicator_of_mem hz,ite_eq_left (show a<z ∧ z<b from hz)]
    · rw [Set.indicator_of_notMem hz,ite_eq_right (show ¬(a<z ∧ z<b) from hz)]
  change (∫ z,if a<z ∧ z<b then w z else 0 ∂volume.restrict (Icc (0:ℝ) S))=_
  have hSub : Ioo a b ⊆ Icc 0 S := fun _ hz=>⟨ha.trans hz.1.le,hz.2.le.trans hb⟩
  rw [hFn,MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hSub,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]

#print axioms effective_ordered_phase_payload_cons
end
end JSP960.TrueFourCycle
