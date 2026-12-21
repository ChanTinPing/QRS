module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.Real
@[expose] public section

/-!
# Zero-one law for events whose sections are singletons or full

A section containing two different values must be the whole line.
For independent atomless coordinates this implies independence of the
event from every finite cylinder. Normalizing its restriction then
recovers the full product measure if the event has positive probability.
No countability of the index type is needed.
-/

namespace GaussianSection
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

variable {I : Type} [DecidableEq I] {E : Set (I → ℝ)}
variable (P : I → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]

private def replace (i : I) (p : (I → ℝ) × ℝ) := Function.update p.1 i p.2

private theorem replace_meas (i : I) : Measurable (replace i) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · subst j
    simp only [replace, Function.update_self]
    exact measurable_snd
  · simp only [replace, Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem replace_mem {i : I} {s : Finset I} (hi : i ∉ s) (t : I → Set ℝ)
    (p : (I → ℝ) × ℝ) :
    replace i p ∈ (s : Set I).pi t ↔ p.1 ∈ (s : Set I).pi t := by
  simp only [Set.mem_pi, Finset.mem_coe]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [replace, Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

private theorem replace_law (i : I) :
    MeasurePreserving (replace i) ((Measure.infinitePi P).prod (P i))
      (Measure.infinitePi P) := by
  refine ⟨replace_meas i, Measure.eq_infinitePi P ?_⟩
  intro s t ht
  rw [Measure.map_apply (replace_meas i) (.pi s.countable_toSet (fun k hk => ht k hk))]
  by_cases hi : i ∈ s
  · have h : replace i ⁻¹' ((s : Set I).pi t) =
        ((s.erase i : Finset I) : Set I).pi t ×ˢ t i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod]
      rw [← replace_mem (Finset.notMem_erase i s) t p]
      simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro hp
        exact ⟨fun k hk => hp k hk.2, by simpa [replace] using hp i hi⟩
      · rintro ⟨hp, hpi⟩ k hk
        by_cases hki : k = i
        · subst k
          simpa [replace] using hpi
        · exact hp k ⟨hki, hk⟩
    rw [h, Measure.prod_prod, Measure.infinitePi_pi _
      (fun k hk => ht k (Finset.mem_of_mem_erase hk))]
    exact Finset.prod_erase_mul _ _ hi
  · have h : replace i ⁻¹' ((s : Set I).pi t) =
        ((s : Set I).pi t) ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, replace_mem hi]
    rw [h, Measure.prod_prod, measure_univ, mul_one, Measure.infinitePi_pi _ ht]

/-- Filling a coordinate if its section contains two distinct values. -/
def FullSections (E : Set (I → ℝ)) : Prop :=
  ∀ (x y : I → ℝ) (i : I), (∀ k, k ≠ i → x k = y k) →
    x i ≠ y i → x ∈ E → y ∈ E → ∀ a : ℝ, Function.update x i a ∈ E

private theorem section_factor (ha : ∀ (i : I) (a : ℝ), P i {a} = 0)
    (hs : FullSections E) (x : I → ℝ) (i : I) (T : Set ℝ) :
    let A := Function.update x i ⁻¹' E
    P i (A ∩ T) = P i A * P i T := by
  intro A
  by_cases h : P i A = 0
  · rw [h, zero_mul]
    exact measure_mono_null Set.inter_subset_left h
  obtain ⟨b, hb⟩ := nonempty_of_measure_ne_zero h
  obtain ⟨c, hc, hcb⟩ : ∃ c ∈ A, c ≠ b := by
    by_contra! hh
    exact h (measure_mono_null (show A ⊆ {b} from fun c hc => hh c hc) (ha i b))
  have he : A = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    have ht := hs (Function.update x i c) (Function.update x i b) i
      (fun k hk => by simp [hk]) (by simpa using hcb) hc hb a
    simpa [A] using ht
  rw [he, Set.univ_inter, measure_univ, one_mul]

private theorem resample (i : I) {B : Set (I → ℝ)} (hm : MeasurableSet B) :
    Measure.infinitePi P B =
      ∫⁻ x, P i (Function.update x i ⁻¹' B) ∂Measure.infinitePi P := by
  have h := (replace_law P i).map_eq
  have hh := congrArg (fun ν : Measure (I → ℝ) => ν B) h
  rw [Measure.map_apply (replace_meas i) hm, Measure.prod_apply (hm.preimage (replace_meas i))] at hh
  exact hh.symm

private theorem cylinder (ha : ∀ (i : I) (a : ℝ), P i {a} = 0)
    (hm : MeasurableSet E) (hs : FullSections E) (s : Finset I)
    (t : I → Set ℝ) (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    Measure.infinitePi P (((s : Set I).pi t) ∩ E) =
      Measure.infinitePi P E * ∏ i ∈ s, P i (t i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht' : ∀ j ∈ s, MeasurableSet (t j) := fun j hj =>
      ht j (Finset.mem_insert_of_mem hj)
    have h₁ := MeasurableSet.pi (insert i s).countable_toSet (fun j hj => ht j hj)
    have h₂ := MeasurableSet.pi s.countable_toSet (fun j hj => ht' j hj)
    rw [Finset.prod_insert hi, mul_comm (P i _), ← mul_assoc, ← ih ht',
      resample P i (h₁.inter hm), resample P i (h₂.inter hm),
      ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
    refine lintegral_congr fun x => ?_
    have ht₁ : Function.update x i ⁻¹' (((insert i s : Finset I) : Set I).pi t ∩ E) =
        (Function.update x i ⁻¹' ((s : Set I).pi t ∩ E)) ∩ t i := by
      ext a
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_insert, forall_eq_or_imp, Function.update_self]
      tauto
    rw [ht₁]
    by_cases hx : x ∈ (s : Set I).pi t
    · have he : Function.update x i ⁻¹' ((s : Set I).pi t ∩ E) =
          Function.update x i ⁻¹' E := by
        ext a
        exact and_iff_right ((replace_mem hi t (x,a)).mpr hx)
      rw [he]
      exact section_factor P ha hs x i (t i)
    · have he : Function.update x i ⁻¹' ((s : Set I).pi t ∩ E) = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun a h => hx ((replace_mem hi t (x,a)).mp h.1)
      simp [he]

/-- The event is trivial for any product of probabilities assigning zero
mass to individual points. -/
theorem product_zero_one (ha : ∀ (i : I) (a : ℝ), P i {a} = 0)
    (hm : MeasurableSet E) (hs : FullSections E) :
    Measure.infinitePi P E = 0 ∨ Measure.infinitePi P E = 1 := by
  by_cases h : Measure.infinitePi P E = 0
  · exact Or.inl h
  right
  have he : (Measure.infinitePi P E)⁻¹ • (Measure.infinitePi P).restrict E =
      Measure.infinitePi P := by
    refine Measure.eq_infinitePi P fun s t ht => ?_
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply
      (.pi s.countable_toSet (fun i hi => ht i hi)), cylinder P ha hm hs s t ht,
      ENNReal.inv_mul_cancel_left h (measure_ne_top _ _)]
  have ht := congrArg (fun ν : Measure (I → ℝ) => ν E) he
  rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hm, Set.inter_self,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _)] at ht
  exact ht.symm

/-- Independent standard Gaussian specialization. -/
theorem zero_one (hm : MeasurableSet E) (hs : FullSections E) :
    Measure.infinitePi (fun _ : I => gaussianReal 0 1) E = 0 ∨
    Measure.infinitePi (fun _ : I => gaussianReal 0 1) E = 1 :=
  product_zero_one _ (fun _ a => gaussianReal_absolutelyContinuous 0 one_ne_zero
    (measure_singleton a)) hm hs

/-- A failure of almost sure membership makes the event null. -/
theorem null (hm : MeasurableSet E) (hs : FullSections E)
    (hn : ¬ ∀ᵐ x ∂Measure.infinitePi (fun _ : I => gaussianReal 0 1), x ∈ E) :
    Measure.infinitePi (fun _ : I => gaussianReal 0 1) E = 0 := by
  rcases zero_one hm hs with h | h
  · exact h
  · exact (hn ((mem_ae_iff_prob_eq_one hm).mpr h)).elim

end
end GaussianSection
