module

public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.Real
@[expose] public section

/-!
# A zero-one law for an event invariant under changing one coordinate

The version with an arbitrary family of independent probabilities allows
unused coordinates, such as the diagonal and the lower triangle of an
array of exchange couplings.
-/

namespace TailInvariant

open MeasureTheory ProbabilityTheory Filter
noncomputable section
variable {I : Type} {E : Set (I → ℝ)}

/-- Invariance under arbitrary changes of one coordinate. -/
def Stable (E : Set (I → ℝ)) : Prop :=
  ∀ (x y : I → ℝ) (i : I), (∀ k, k ≠ i → x k = y k) → (x ∈ E ↔ y ∈ E)

theorem stable_of_update [DecidableEq I]
    (h : ∀ (x : I → ℝ) (i : I) (a : ℝ), x ∈ E → Function.update x i a ∈ E) : Stable E := by
  have ht (x y : I → ℝ) (i : I) (he : ∀ k, k ≠ i → x k = y k) (hx : x ∈ E) : y ∈ E := by
    have hu : Function.update x i (y i) = y := by
      funext k
      by_cases hk : k = i
      · subst k
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hk, he k hk]
    exact hu ▸ h x i (y i) hx
  exact fun x y i he => ⟨ht x y i he, ht y x i (fun k hk => (he k hk).symm)⟩

theorem Stable.finite (hs : Stable E) {s : Set I} (h : s.Finite)
    (x y : I → ℝ) (he : ∀ k, k ∉ s → x k = y k) : x ∈ E ↔ y ∈ E := by
  classical
  induction s, h using Set.Finite.induction_on generalizing x y with
  | empty =>
    rw [show x = y from funext fun i => he i (Set.notMem_empty i)]
  | @insert i s _ _ ih =>
    let z := Function.update x i (y i)
    refine (hs x z i (fun k hk => (Function.update_of_ne hk _ _).symm)).trans (ih z y ?_)
    intro k hk
    by_cases hki : k = i
    · subst k
      simp [z]
    · rw [show z k = x k from Function.update_of_ne hki _ _]
      exact he k (by simp [hki,hk])

abbrev coordinate (i : I) : MeasurableSpace (I → ℝ) :=
  (inferInstance : MeasurableSpace ℝ).comap (fun x => x i)

/-- Set every omitted coordinate to zero. The value of the event is
unchanged and the replacement map uses only the remaining coordinates. -/
theorem tail_measurable (hm : MeasurableSet E) (hs : Stable E) :
    MeasurableSet[limsup (coordinate (I := I)) cofinite] E := by
  classical
  rw [limsup_eq_iInf_iSup]
  refine MeasurableSpace.measurableSet_iInf.mpr fun s => ?_
  refine MeasurableSpace.measurableSet_iInf.mpr fun h => ?_
  let replace (x : I → ℝ) (i : I) := if i ∈ s then x i else 0
  have hf : @Measurable _ _ (⨆ i ∈ s, coordinate i) _ replace := by
    refine @Measurable.of_eval (I → ℝ) I (fun _ => ℝ) (⨆ i ∈ s, coordinate i) _
      replace fun i => ?_
    by_cases hi : i ∈ s
    · simp only [replace, ite_eq_left hi]
      exact Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ s) => coordinate j) i hi)
    · simp only [replace, ite_eq_right hi]
      exact @measurable_const ℝ (I → ℝ) _ (⨆ i ∈ s, coordinate i) 0
  have he : E = replace ⁻¹' E := by
    ext x
    apply hs.finite (mem_cofinite.mp h) x (replace x)
    intro k hk
    simp [replace, show k ∈ s from not_not.mp hk]
  exact he.symm ▸ (hm.preimage hf)

theorem zero_one (P : I → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (hm : MeasurableSet E) (hs : Stable E) :
    Measure.infinitePi P E = 0 ∨ Measure.infinitePi P E = 1 := by
  have he (i : I) : coordinate i ≤ (inferInstance : MeasurableSpace (I → ℝ)) :=
    (measurable_pi_apply i).comap_le
  have hi : iIndep coordinate (Measure.infinitePi P) :=
    (iIndepFun_infinitePi (P := P) (X := fun _ x => x) (fun _ => measurable_id)).iIndep
  apply measure_zero_or_one_of_measurableSet_limsup he hi (p := Set.Finite)
    (ns := fun s : Finset I => (s : Set I)) _ _ _ _ (tail_measurable hm hs)
  · intro t ht
    simpa only [mem_cofinite, compl_compl] using ht
  · exact Monotone.directed_le fun _ _ h => Finset.coe_subset.mpr h
  · exact fun s => s.finite_toSet
  · exact fun i => ⟨{i}, Finset.mem_singleton_self i⟩

/-- If even one consequence fails on a set of positive probability,
the invariant event is null. -/
theorem null (P : I → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (hm : MeasurableSet E) (hs : Stable E) {C : (I → ℝ) → Prop}
    (ht : ∀ x ∈ E, C x) (hn : ¬ ∀ᵐ x ∂Measure.infinitePi P, C x) :
    Measure.infinitePi P E = 0 := by
  rcases zero_one P hm hs with h|h
  · exact h
  · have ha : ∀ᵐ x ∂Measure.infinitePi P, x ∈ E := (mem_ae_iff_prob_eq_one hm).mpr h
    exact (hn (ha.mono ht)).elim

end
end TailInvariant
