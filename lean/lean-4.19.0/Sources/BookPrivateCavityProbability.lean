module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- A clock at most t kills the pivot only when both independent child
private subqueries survive up to that clock. -/
def pairedEvent (S : Set (ℝ × A)) (R : Set (ℝ × B)) (t : ℝ) :
    Set (ℝ × (A × B)) :=
  {x | x.1 ∈ Ioc 0 t ∧ (x.1, x.2.1) ∈ S ∧ (x.1, x.2.2) ∈ R}

theorem measurable_pairedEvent (S : Set (ℝ × A)) (R : Set (ℝ × B)) (t : ℝ)
    (hS : MeasurableSet S) (hR : MeasurableSet R) :
    MeasurableSet (pairedEvent S R t) := by
  exact (measurableSet_Ioc.preimage measurable_fst).inter
    ((hS.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      (hR.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

theorem paired_hit_mass (μ : Measure ℝ) (ν : Measure A) (η : Measure B)
    [SFinite ν] [SFinite η]
    (S : Set (ℝ × A)) (R : Set (ℝ × B)) (t : ℝ)
    (hS : MeasurableSet S) (hR : MeasurableSet R) :
    (μ.prod (ν.prod η)) (pairedEvent S R t) =
      ∫⁻ x in Ioc 0 t, ν (Prod.mk x ⁻¹' S) * η (Prod.mk x ⁻¹' R) ∂μ := by
  rw [Measure.prod_apply (measurable_pairedEvent S R t hS hR), ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioc 0 t
  · rw [indicator_of_mem hx]
    have hh : Prod.mk x ⁻¹' pairedEvent S R t =
        (Prod.mk x ⁻¹' S) ×ˢ (Prod.mk x ⁻¹' R) := by
      ext y
      change (x ∈ Ioc 0 t ∧ (x, y.1) ∈ S ∧ (x, y.2) ∈ R) ↔ _
      simp only [hx, true_and]
      rfl
    rw [hh, Measure.prod_prod]
  · rw [indicator_of_notMem hx]
    have hh : Prod.mk x ⁻¹' pairedEvent S R t = ∅ := by
      ext y
      change (x ∈ Ioc 0 t ∧ (x, y.1) ∈ S ∧ (x, y.2) ∈ R) ↔ False
      simp only [hx, false_and]
    rw [hh, measure_empty]

variable {J : Type*} [Fintype J]
variable {X : J → Type*} [∀ j, MeasurableSpace (X j)]

theorem private_all_fail (μ : (j : J) → Measure (X j))
    [∀ j, IsProbabilityMeasure (μ j)] (H : (j : J) → Set (X j))
    (hH : ∀ j, MeasurableSet (H j)) :
    (Measure.pi μ) (univ.pi (fun j => (H j)ᶜ)) =
      ∏ j, (1 - μ j (H j)) := by
  rw [Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro j _
  simpa only [measure_univ] using (measure_compl (μ := μ j) (hH j) (measure_ne_top _ _))

end JSP960.BookPrivateCavity
