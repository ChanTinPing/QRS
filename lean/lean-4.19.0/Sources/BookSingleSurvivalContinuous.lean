module

public import BookSingleSurvivalCoupling
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Fintype.Perm
@[expose] public section

/-!
# Continuous-correct law of the adaptive no-repeat synchronization

A deterministic tape bijection which permutes its coordinates on each
measurable piece preserves the i.i.d. product measure. For the explicit
adaptive swap encoder, the pieces are its permutation-plan fibers. The
law does not require honest physical clocks to be independent after a
positive ideal query; all equalities here are before that conditioning.
-/

namespace JSP960.BookSingleSurvival.Continuous

open MeasureTheory Set

universe u v w z

variable {S : Type u} {V : Type w} [Fintype S] [MeasurableSpace V]

/-- Coordinate permutations act measurably and preserve the i.i.d. law. -/
def readPerm (e : Equiv.Perm S) : (S → V) ≃ᵐ (S → V) :=
  MeasurableEquiv.piCongrLeft (fun _ : S => V) e.symm

omit [Fintype S] in
@[simp] theorem readPerm_apply (e : Equiv.Perm S) (x : S → V) (a : S) :
    readPerm e x a = x (e a) := by
  simpa [readPerm] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : S => V) e.symm x (e a)

theorem readPerm_preserves (μ : Measure V) [SigmaFinite μ] (e : Equiv.Perm S) :
    MeasurePreserving (readPerm e)
      (Measure.pi (fun _ : S => μ)) (Measure.pi (fun _ : S => μ)) :=
  measurePreserving_piCongrLeft (fun _ : S => μ) e.symm

/-- There is no assumption that any piece is invariant under its own
permutation. The inverse image of an image-piece supplies the right
partition for the change of measure. -/
theorem piecewise_perm_preserves (μ : Measure V) [SigmaFinite μ]
    (E : (S → V) ≃ (S → V)) (plan : (S → V) → Equiv.Perm S)
    (hE : ∀ x a, E x a = x (plan x a))
    (hPlan : ∀ e, MeasurableSet {x | plan x = e}) :
    MeasurePreserving E (Measure.pi (fun _ : S => μ)) (Measure.pi (fun _ : S => μ)) := by
  classical
  let M := Measure.pi (fun _ : S => μ)
  let F := fun e : Equiv.Perm S => {x | plan x = e}
  let G := fun e : Equiv.Perm S => {y | plan (E.symm y) = e}
  have point (x : S → V) : E x = readPerm (plan x) x := by
    funext a
    simpa only [readPerm_apply] using hE x a
  have key (e : Equiv.Perm S) : G e = (readPerm e).symm ⁻¹' F e := by
    ext y
    change (plan (E.symm y) = e ↔ plan ((readPerm e).symm y) = e)
    constructor
    · intro h
      have hh : y = readPerm e (E.symm y) := by
        simpa only [Equiv.apply_symm_apply, h] using point (E.symm y)
      rw [← (readPerm e).symm_apply_apply (E.symm y)] at h
      rw [← hh] at h
      exact h
    · intro h
      have hh : E ((readPerm e).symm y) = y := by
        simpa only [h, MeasurableEquiv.apply_symm_apply] using point ((readPerm e).symm y)
      rw [← hh, Equiv.symm_apply_apply]
      exact h
  have hmG (e : Equiv.Perm S) : MeasurableSet (G e) := by
    rw [key]
    exact (hPlan e).preimage (readPerm e).symm.measurable
  have disF : Pairwise (Function.onFun Disjoint F) := by
    intro e d hed
    exact Set.disjoint_left.mpr (fun _ he hd => hed (he.symm.trans hd))
  have disG : Pairwise (Function.onFun Disjoint G) := by
    intro e d hed
    exact Set.disjoint_left.mpr (fun _ he hd => hed (he.symm.trans hd))
  have coverF (T : Set (S → V)) :
      E ⁻¹' T = ⋃ e, F e ∩ (readPerm e) ⁻¹' T := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      exact ⟨plan x, rfl, (point x) ▸ hx⟩
    · rintro ⟨e, he, hx⟩
      change plan x = e at he
      rw [point x, he]
      exact hx
  have coverG (T : Set (S → V)) : T = ⋃ e, G e ∩ T := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨plan (E.symm y), rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hmE : Measurable E := by
    intro T hT
    rw [coverF]
    exact MeasurableSet.iUnion (fun e => (hPlan e).inter (hT.preimage (readPerm e).measurable))
  refine ⟨hmE, ?_⟩
  apply Measure.ext
  intro T hT
  change Measure.map E M T = M T
  rw [Measure.map_apply hmE hT]
  calc
    M (E ⁻¹' T) = M (⋃ e, F e ∩ (readPerm e) ⁻¹' T) := by rw [coverF]
    _ = ∑' e, M (F e ∩ (readPerm e) ⁻¹' T) := by
      apply measure_iUnion
      · exact pairwise_disjoint_mono disF (fun _ => inter_subset_left)
      · intro e
        exact (hPlan e).inter (hT.preimage (readPerm e).measurable)
    _ = ∑' e, M (G e ∩ T) := by
      congr 1
      funext e
      have heq : F e ∩ (readPerm e) ⁻¹' T = (readPerm e) ⁻¹' (G e ∩ T) := by
        rw [key]
        ext x
        simp [F]
      rw [heq]
      exact (readPerm_preserves μ e).measure_preimage ((hmG e).inter hT).nullMeasurableSet
    _ = M (⋃ e, G e ∩ T) := by
      symm
      apply measure_iUnion
      · exact pairwise_disjoint_mono disG (fun _ => inter_subset_left)
      · intro e
        exact (hmG e).inter hT
    _ = M T := by rw [← coverG]

variable {O : Type u} {K : Type v} {A : Type z}
variable [DecidableEq O] [DecidableEq K]

/-- Compute the physical/logical coordinate permutation selected by the
forward synchronization. The recorded direction is the lookup direction
for a tape, hence the child permutation acts first. -/
def encodePlan (kind : O → K) :
    Program O V A → Seen O K → Tape O K V → Equiv.Perm (O ⊕ K)
  | .stop _, _, _ => Equiv.refl _
  | .ask o cont, s, x =>
    match s (kind o) with
    | none =>
      (encodePlan kind (cont (x (.inl o))) (remember s (kind o) o)
        (exchange o (kind o) x)).trans (Equiv.swap (Sum.inl o) (Sum.inr (kind o)))
    | some p => if p = o then encodePlan kind (cont (x (.inr (kind o)))) s x
      else Equiv.refl _

omit [MeasurableSpace V] in
theorem encode_equals_plan (kind : O → K) (P : Program O V A) (s : Seen O K)
    (x : Tape O K V) (a : O ⊕ K) :
    encode kind P s x a = x (encodePlan kind P s x a) := by
  induction P generalizing s x a with
  | stop ans => rfl
  | ask o cont ih =>
    cases hh : s (kind o) with
    | none =>
      simp only [encode, encodePlan, hh, Equiv.trans_apply]
      exact ih (x (.inl o)) _ (exchange o (kind o) x) a
    | some p =>
      by_cases hp : p = o
      · simpa only [encode, encodePlan, hh, hp, ite_true] using ih (x (.inr (kind o))) s x a
      · simp [encode, encodePlan, hh, hp]

variable [Fintype O] [Fintype K]

/-- Continuous i.i.d. law is preserved by the actual adaptive encoder,
provided its discrete choices have measurable fibers. -/
theorem encode_preserves_law (μ : Measure V) [SigmaFinite μ]
    (kind : O → K) (P : Program O V A) (s : Seen O K)
    (hPlan : ∀ e, MeasurableSet {x | encodePlan kind P s x = e}) :
    MeasurePreserving (encode kind P s)
      (Measure.pi (fun _ : O ⊕ K => μ)) (Measure.pi (fun _ : O ⊕ K => μ)) :=
  piecewise_perm_preserves μ (tapeEquiv kind P s) (encodePlan kind P s)
    (encode_equals_plan kind P s) hPlan

/-- Continuous counterpart of the finite correct-marginal lower bound.
The good physical outcome event is measurable, and the encoded tape has
the full original law. -/
theorem shared_success_lower_continuous (μ : Measure V) [SigmaFinite μ]
    (kind : O → K) (P : Program O V A) (success : A → Prop)
    (hPlan : ∀ e, MeasurableSet {x | encodePlan kind P (fun _ => none) x = e})
    (hReal : MeasurableSet {x : Tape O K V |
      success (P.run (fun o => x (.inr (kind o)))).2}) :
    (Measure.pi (fun _ : O ⊕ K => μ)) {x |
        success (P.run (fun o => x (.inl o))).2 ∧
          NoConflict kind (P.run (fun o => x (.inl o))).1} ≤
      (Measure.pi (fun _ : O ⊕ K => μ)) {x |
        success (P.run (fun o => x (.inr (kind o)))).2} := by
  have he := (encode_preserves_law μ kind P (fun _ => none) hPlan).measure_preimage
    hReal.nullMeasurableSet
  rw [← he]
  apply measure_mono
  intro x hx
  change success (P.run (fun o => encode kind P (fun _ => none) x (.inr (kind o)))).2
  rw [encode_run_eq_of_noConflict kind P x hx.2]
  exact hx.1

end JSP960.BookSingleSurvival.Continuous
