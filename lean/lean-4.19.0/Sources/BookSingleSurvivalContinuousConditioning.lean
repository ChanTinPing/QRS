import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Conditioning all occurrence blocks with general clock laws

The relevant conditioning is a product rectangle. Its restriction is
exactly the product of the restrictions, even for continuous clock tapes.
A test on a fixed set of blocks therefore only pays those local retention
probabilities. The other block factors cancel before the bound is taken.
-/

namespace JSP960.BookSingleSurvival.ContinuousConditioning

open MeasureTheory Set
open scoped BigOperators ENNReal

universe u v t

variable {I : Type u} [Fintype I] {X : I → Type v}
variable [∀ i, MeasurableSpace (X i)]

def allKeep (K : ∀ i, Set (X i)) : Set (∀ i, X i) := Set.univ.pi K

theorem measurableSet_allKeep (K : ∀ i, Set (X i)) (hK : ∀ i, MeasurableSet (K i)) :
    MeasurableSet (allKeep K) :=
  MeasurableSet.pi Set.countable_univ (fun i _ => hK i)

theorem restrict_allKeep (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (K : ∀ i, Set (X i)) :
    (Measure.pi μ).restrict (allKeep K) = Measure.pi (fun i => (μ i).restrict (K i)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.restrict_apply (MeasurableSet.pi Set.countable_univ (fun i _ => hs i)),
    allKeep, ← Set.pi_inter_distrib, Measure.pi_pi]
  exact Finset.prod_congr rfl (fun i _ => (Measure.restrict_apply (hs i)).symm)

/-- Normalize the all-positive restriction. Division is only meaningful
as probability conditioning when the retention product is nonzero. -/
noncomputable def afterAll (μ : ∀ i, Measure (X i)) (K : ∀ i, Set (X i)) :
    Measure (∀ i, X i) :=
  ((Measure.pi μ) (allKeep K))⁻¹ • (Measure.pi μ).restrict (allKeep K)

theorem afterAll_apply (μ : ∀ i, Measure (X i)) (K : ∀ i, Set (X i))
    (E : Set (∀ i, X i)) (hE : MeasurableSet E) :
    afterAll μ K E = (Measure.pi μ) (E ∩ allKeep K) / (Measure.pi μ) (allKeep K) := by
  rw [afterAll, Measure.smul_apply, Measure.restrict_apply hE,
    ENNReal.div_eq_inv_mul, smul_eq_mul]

/-- Select finitely many complete tape blocks. -/
def select (p : I → Prop) (x : ∀ i, X i) : ∀ i : Subtype p, X i :=
  fun i => x i

omit [Fintype I] in
theorem measurable_select (p : I → Prop) :
    Measurable (select (X := X) p) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (i : I))

/-- Exact selected-block conditional law. The unsupported outside blocks
appear in two products and cancel; the original all-positive product
never appears in a relative error bound for this local test. -/
theorem afterAll_select_eq (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (K : ∀ i, Set (X i)) (hp : ∀ i, μ i (K i) ≠ 0)
    (p : I → Prop) [DecidablePred p]
    (B : Set (∀ i : Subtype p, X i)) (hB : MeasurableSet B) :
    afterAll μ K (select p ⁻¹' B) =
      (Measure.pi (fun i : Subtype p => (μ i).restrict (K i))) B /
        (∏ i : Subtype p, μ i (K i)) := by
  classical
  let ν := fun i => (μ i).restrict (K i)
  let S := Subtype p
  let T := {i // ¬p i}
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  have hpres := measurePreserving_piEquivPiSubtypeProd ν p
  have hset : select p ⁻¹' B = e ⁻¹' (B ×ˢ (univ : Set (∀ i : T, X i))) := by
    ext x
    simp [select, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    rfl
  have hnum : (Measure.pi ν) (select p ⁻¹' B) =
      (Measure.pi (fun i : S => ν i)) B * ∏ i : T, μ i (K i) := by
    rw [hset, hpres.measure_preimage (hB.prod MeasurableSet.univ).nullMeasurableSet,
       Measure.prod_prod, Measure.pi_univ]
    simp [ν, Measure.restrict_apply]
    rfl
  have hden : (Measure.pi μ) (allKeep K) = ∏ i, μ i (K i) := Measure.pi_pi μ K
  change ((Measure.pi μ) (allKeep K))⁻¹ •
    (Measure.pi μ).restrict (allKeep K) (select p ⁻¹' B) = _
  rw [smul_eq_mul, ← ENNReal.div_eq_inv_mul, restrict_allKeep μ K, hnum, hden,
    ← Fintype.prod_subtype_mul_prod_subtype p (fun i => μ i (K i))]
  exact ENNReal.mul_div_mul_right _ _
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
    (ENNReal.prod_ne_top (fun i _ => measure_ne_top (μ i) (K i)))

/-- A fixed witness supported on selected blocks costs only their
retention probabilities, for arbitrarily distributed finite clock laws. -/
theorem afterAll_select_le (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (K : ∀ i, Set (X i)) (hp : ∀ i, μ i (K i) ≠ 0)
    (p : I → Prop) [DecidablePred p]
    (B : Set (∀ i : Subtype p, X i)) (hB : MeasurableSet B) :
    afterAll μ K (select p ⁻¹' B) ≤
      (Measure.pi (fun i : Subtype p => μ i)) B / (∏ i : Subtype p, μ i (K i)) := by
  classical
  rw [afterAll_select_eq μ K hp p B hB, ← restrict_allKeep]
  exact ENNReal.div_le_div_right (Measure.le_iff.mp Measure.restrict_le_self B hB) _

/-- The block marginal has the original product law, when all unsampled
blocks have normalized probability laws. -/
theorem measure_select (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : I → Prop) [DecidablePred p]
    (B : Set (∀ i : Subtype p, X i)) (hB : MeasurableSet B) :
    (Measure.pi μ) (select p ⁻¹' B) = (Measure.pi (fun i : Subtype p => μ i)) B := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  let T := {i // ¬p i}
  have hset : select p ⁻¹' B = e ⁻¹' (B ×ˢ (univ : Set (∀ i : T, X i))) := by
    ext x
    simp [select, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    rfl
  rw [hset,
    (measurePreserving_piEquivPiSubtypeProd μ p).measure_preimage (hB.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, measure_univ, mul_one]

/-- Cover bad events on the conditioning rectangle only. There is no
independence assumption between distinct covering tests. -/
theorem afterAll_union_bound {J : Type t}
    (μ : ∀ i, Measure (X i)) (K : ∀ i, Set (X i))
    (js : Finset J) (bad : Set (∀ i, X i)) (E : J → Set (∀ i, X i))
    (hbad : MeasurableSet bad) (hE : ∀ j, MeasurableSet (E j))
    (hcover : bad ∩ allKeep K ⊆ (⋃ j ∈ js, E j)) :
    afterAll μ K bad ≤ ∑ j ∈ js, afterAll μ K (E j) := by
  classical
  have h : bad ∩ allKeep K ⊆ (⋃ j ∈ js, E j) ∩ allKeep K :=
    fun _ hx => ⟨hcover hx, hx.2⟩
  have hm : MeasurableSet (⋃ j ∈ js, E j) := js.measurableSet_biUnion (fun j _ => hE j)
  calc
    _ ≤ afterAll μ K (⋃ j ∈ js, E j) := by
      rw [afterAll_apply μ K bad hbad, afterAll_apply μ K _ hm]
      exact ENNReal.div_le_div_right (measure_mono h) _
    _ ≤ _ := measure_biUnion_finset_le js E

/-- At most two selected blocks carry the collision witness. An occurrence
paired with itself only pays the unique selected block once. -/
theorem afterAll_two_blocks_le
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (K : ∀ i, Set (X i)) (hp : ∀ i, μ i (K i) ≠ 0)
    (s : Finset I) (hs : s.card ≤ 2)
    (B : Set (∀ i : {i // i ∈ s}, X i)) (hB : MeasurableSet B)
    (b : ℝ≥0∞) (hb : b ≤ 1) (hkeep : ∀ i ∈ s, b ≤ μ i (K i)) :
    afterAll μ K (select (· ∈ s) ⁻¹' B) ≤
      (Measure.pi μ) (select (· ∈ s) ⁻¹' B) / b ^ 2 := by
  classical
  rw [measure_select μ _ B hB]
  apply (afterAll_select_le μ K hp (· ∈ s) B hB).trans
  apply ENNReal.div_le_div_left
  have hpow : b ^ 2 ≤ b ^ s.card := pow_le_pow_of_le_one (by positivity) hb hs
  have hprod : b ^ s.card ≤ ∏ i ∈ s, μ i (K i) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) hkeep
  exact hpow.trans (by
    convert hprod using 1
    exact (Finset.prod_subtype s (fun _ => Iff.rfl) (fun i : I => μ i (K i))).symm)

/-- A two-block measurable witness, holding on the full tape by pullback. -/
structure PairWitness where
  support : Finset I
  localEvent : Set (∀ i : {i // i ∈ support}, X i)
  measurable : MeasurableSet localEvent

def PairWitness.event (W : PairWitness (X := X)) : Set (∀ i, X i) :=
  select (· ∈ W.support) ⁻¹' W.localEvent

omit [Fintype I] in
theorem PairWitness.measurable_event (W : PairWitness (X := X)) :
    MeasurableSet W.event :=
  W.measurable.preimage (measurable_select _)

/-- The complete conditional two-block union bound in the atomless or
arbitrary-clock setting, in terms of unconditional witness masses. -/
theorem conditional_conflict_le_pair_sum {J : Type t}
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (K : ∀ i, Set (X i)) (hp : ∀ i, μ i (K i) ≠ 0)
    (js : Finset J) (bad : Set (∀ i, X i)) (W : J → PairWitness (X := X))
    (hbad : MeasurableSet bad) (hs : ∀ j ∈ js, (W j).support.card ≤ 2)
    (b : ℝ≥0∞) (hb : b ≤ 1)
    (hkeep : ∀ j ∈ js, ∀ i ∈ (W j).support, b ≤ μ i (K i))
    (hcover : bad ∩ allKeep K ⊆ (⋃ j ∈ js, (W j).event)) :
    afterAll μ K bad ≤ ∑ j ∈ js, (Measure.pi μ) (W j).event / b ^ 2 := by
  apply (afterAll_union_bound μ K js bad (fun j => (W j).event)
    hbad (fun j => (W j).measurable_event) hcover).trans
  apply Finset.sum_le_sum
  intro j hj
  exact afterAll_two_blocks_le μ K hp (W j).support (hs j hj)
    (W j).localEvent (W j).measurable b hb (hkeep j hj)

/-- Relative lower bound on conflict-free ideal success, using any
conditional error estimate. A no-repeat coupling can then transfer
this exact lower bound to genuine success. -/
theorem good_mass_ge_relative (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (K : ∀ i, Set (X i))
    (hp : ∀ i, μ i (K i) ≠ 0) (hK : ∀ i, MeasurableSet (K i))
    (bad : Set (∀ i, X i)) (hbad : MeasurableSet bad)
    (budget : ℝ≥0∞) (herr : afterAll μ K bad ≤ budget) :
    (Measure.pi μ) (allKeep K) * (1 - budget) ≤ (Measure.pi μ) (allKeep K \ bad) := by
  classical
  let M := Measure.pi μ
  let A := allKeep K
  have hz : M A ≠ 0 := by
    change (Measure.pi μ) (allKeep K) ≠ 0
    rw [allKeep, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have ht : M A ≠ ⊤ := measure_ne_top M A
  have h := mul_le_mul_left' herr (M A)
  rw [afterAll_apply μ K bad hbad] at h
  change M A * (M (bad ∩ A) / M A) ≤ M A * budget at h
  rw [ENNReal.mul_div_cancel hz ht, Set.inter_comm bad A] at h
  have hm : M (A \ bad) = M A - M (A ∩ bad) := by
    change M (A \ bad) = M A - M (A ∩ bad)
    have he : A \ bad = A \ (A ∩ bad) := by ext x; simp
    rw [he]
    apply measure_diff Set.inter_subset_left
    · exact ((measurableSet_allKeep K hK).inter hbad).nullMeasurableSet
    · exact measure_ne_top _ _
  rw [ENNReal.mul_sub (fun _ _ => ht), mul_one]
  exact (tsub_le_tsub_left h _).trans_eq hm.symm

end JSP960.BookSingleSurvival.ContinuousConditioning
