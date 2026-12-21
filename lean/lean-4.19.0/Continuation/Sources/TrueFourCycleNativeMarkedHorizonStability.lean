module

-- Unverified source: local horizon bridge after the measured source stack.
public import TrueFourCycleNativeEffectiveTimeMeasurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! Changing the root horizon does not replay the internal gates;
only the outer deadline comparisons can change. Finite marked reads
are therefore locally constant off the named/death ties. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem native_marked_deterministic_threshold_locally_constant (a t : ℝ) (h : a ≠ t) :
    ∀ᶠ s in 𝓝 t, (a<s ↔ a<t) ∧ (s<a ↔ t<a) := by
  rcases lt_or_gt_of_ne h with hlt|hgt
  · filter_upwards [Ioi_mem_nhds hlt] with s hs
    change a<s at hs
    exact ⟨iff_of_true hs hlt,iff_of_false (not_lt_of_gt hs) (not_lt_of_gt hlt)⟩
  · filter_upwards [Iio_mem_nhds hgt] with s hs
    change s<a at hs
    exact ⟨iff_of_false (not_lt_of_gt hs) (not_lt_of_gt hgt),iff_of_true hs hgt⟩

theorem native_marked_path_endpoint_locally_constant (D t : ℝ) (ls : List EffectivePathStep)
    (hD : D ≠ t) (hMarks : ∀ z∈ls,z.mark≠t) :
    ∀ᶠ s in 𝓝 t, effectivePathEndpoint D ls s = effectivePathEndpoint D ls t := by
  cases ls with
  | nil =>
    filter_upwards [native_marked_deterministic_threshold_locally_constant D t hD] with s hs
    have h : (s<D) ↔ (t<D) := hs.2
    simp only [effectivePathEndpoint,normalizedEffectivePath, Bool.and_true]
    exact Bool.decide_congr h
  | cons z zs =>
    filter_upwards [native_marked_deterministic_threshold_locally_constant D t hD,
      native_marked_deterministic_threshold_locally_constant z.mark t (hMarks z (by simp))]
      with s hDs hz
    have h₁ : (s<D) ↔ (t<D) := hDs.2
    have h₂ : (z.mark<s ∧ z.mark<z.nextDeath ∧ z.mark<z.sideDeath) ↔
        (z.mark<t ∧ z.mark<z.nextDeath ∧ z.mark<z.sideDeath) :=
      hz.1.and Iff.rfl
    unfold effectivePathEndpoint normalizedEffectivePath EffectivePathStep.eligible
    rw [Bool.decide_congr h₁,Bool.decide_congr h₂]

theorem native_marked_tetra_bit_locally_constant (mark : Fin 3→ℝ)
    (life : TetraPortKey→ℝ) (i : Fin 3) (t : ℝ)
    (hm : mark i ≠ t) (hd : life (.inl i) ≠ t) :
    ∀ᶠ s in 𝓝 t,packedTetraRead mark life i s = packedTetraRead mark life i t := by
  classical
  filter_upwards [native_marked_deterministic_threshold_locally_constant (mark i) t hm,
    native_marked_deterministic_threshold_locally_constant (life (.inl i)) t hd] with s hM hD
  unfold packedTetraRead
  apply congrArg pathBoolWeight
  apply Bool.decide_congr
  exact hD.2.and (not_congr (Iff.rfl.and hM.1))

theorem native_marked_integral_continuousAt_of_local_agreement
    {X Ω : Type*} [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : X→Ω→ℝ) (x : X)
    (hM : ∀ t, Measurable (F t)) (B : ℝ) (hB : ∀ t z, |F t z|≤B)
    (hAgree : ∀ᵐ z ∂μ, ∀ᶠ t in 𝓝 x, F t z=F x z) :
    ContinuousAt (fun t=>∫ z,F t z ∂μ) x := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _=>B)
    (Filter.Eventually.of_forall fun t=>(hM t).aestronglyMeasurable) ?_
    (integrable_const B) ?_
  · exact Filter.Eventually.of_forall fun t=>Filter.Eventually.of_forall fun z=>by
      rw [Real.norm_eq_abs]
      exact hB t z
  · filter_upwards [hAgree] with z hz
    exact tendsto_const_nhds.congr' (hz.mono (fun _ ht=>Eq.symm ht))

#print axioms native_marked_integral_continuousAt_of_local_agreement
end
end JSP960.TrueFourCycle
