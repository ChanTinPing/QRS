module

public import BookJointSurvivalMeasurable
@[expose] public section

/-!
The private cavity message equations come from disjoint occurrence
blocks and integration over the one candidate clock.
-/

namespace JSP960.BookJointSurvival
open MeasureTheory Set
open scoped BigOperators ENNReal

def childLiveFiber {X : Type*} (L : Set (ℝ × X)) (t : ℝ) : Set X :=
  (fun x => (t,x)) ⁻¹' L

def candidateHitSet {X Y : Type*} (L : Set (ℝ × X)) (R : Set (ℝ × Y)) (t : ℝ) :
    Set (ℝ × X × Y) :=
  {z | z.1 < t ∧ (z.1,z.2.1) ∈ L ∧ (z.1,z.2.2) ∈ R}

theorem measurable_candidateHitSet {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {L : Set (ℝ × X)} {R : Set (ℝ × Y)} (hL : MeasurableSet L) (hR : MeasurableSet R) (t : ℝ) :
    MeasurableSet (candidateHitSet L R t) := by
  exact (measurableSet_lt measurable_fst measurable_const).inter
    ((hL.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      (hR.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

/-- Exactly one root-candidate clock is integrated; conditional on that
clock the two private child blocks contribute the product of their live
probabilities. -/
theorem private_candidate_hit_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure ℝ) (ν : Measure X) (ξ : Measure Y)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {L : Set (ℝ × X)} {R : Set (ℝ × Y)} (hL : MeasurableSet L) (hR : MeasurableSet R) (t : ℝ) :
    (μ.prod (ν.prod ξ)) (candidateHitSet L R t) =
      ∫⁻ s in Iio t, ν (childLiveFiber L s) * ξ (childLiveFiber R s) ∂μ := by
  classical
  rw [Measure.prod_apply (measurable_candidateHitSet hL hR t),← lintegral_indicator measurableSet_Iio]
  apply lintegral_congr
  intro s
  by_cases hs : s < t
  · have he : Prod.mk s ⁻¹' candidateHitSet L R t =
        childLiveFiber L s ×ˢ childLiveFiber R s := by
      ext z
      simp [candidateHitSet,childLiveFiber,hs]
    rw [he,Measure.prod_prod,Set.indicator_of_mem (show s ∈ Iio t from hs)]
  · have he : Prod.mk s ⁻¹' candidateHitSet L R t = ∅ := by
      ext z
      simp [candidateHitSet,hs]
    rw [he,measure_empty,Set.indicator_of_not_mem (show s ∉ Iio t from hs)]

/-- No independence is asserted for real scanned types. In the private
product indexed by whole candidate blocks, no enabled successful child
is exactly the product of the complementary hit probabilities. -/
theorem private_root_no_hit_product {J : Type*} [Fintype J] (X : J → Type*)
    [∀ j, MeasurableSpace (X j)] (ν : (j : J) → Measure (X j))
    [∀ j, IsProbabilityMeasure (ν j)] (hits : (j : J) → Set (X j))
    (hM : ∀ j, MeasurableSet (hits j)) :
    (Measure.pi ν) {x | ∀ j, x j ∉ hits j} =
      ∏ j, (1-ν j (hits j)) := by
  have hEq : {x | ∀ j, x j ∉ hits j} = Set.univ.pi (fun j => (hits j)ᶜ) := by
    ext x
    simp
  rw [hEq,Measure.pi_pi]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [measure_compl (hM j) (measure_ne_top _ _),measure_univ]

/-- Concrete product-of-integrals update for a private root or a directed
message with the parent removed from J. This is one step of the cavity
recurrence, and uses exact atomless clock times if μ is atomless. -/
theorem private_cavity_update {J : Type*} [Fintype J] (X Y : J → Type*)
    [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (Y j)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : (j : J) → Measure (X j)) (ξ : (j : J) → Measure (Y j))
    [∀ j, IsProbabilityMeasure (ν j)] [∀ j, IsProbabilityMeasure (ξ j)]
    (L : (j : J) → Set (ℝ × X j)) (R : (j : J) → Set (ℝ × Y j))
    (hL : ∀ j, MeasurableSet (L j)) (hR : ∀ j, MeasurableSet (R j)) (t : ℝ) :
    (Measure.pi (fun j => μ.prod ((ν j).prod (ξ j))))
      {x | ∀ j, x j ∉ candidateHitSet (L j) (R j) t} =
      ∏ j, (1- ∫⁻ s in Iio t, ν j (childLiveFiber (L j) s) *
        ξ j (childLiveFiber (R j) s) ∂μ) := by
  rw [private_root_no_hit_product _ _ _ (fun j => measurable_candidateHitSet (hL j) (hR j) t)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [private_candidate_hit_integral μ (ν j) (ξ j) (hL j) (hR j)]

end JSP960.BookJointSurvival

