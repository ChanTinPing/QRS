module

public import TrueFourCycleEffectiveGateDifference
@[expose] public section

/-! Bound an effective centered moment by its genuine finite
multiworld eligibility event, after applying signed cancellation.
Eligibility of gates may share lifetimes within or between the
sweeps; this theorem never replaces that event by a product. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
noncomputable section

variable {I : Type*} [DecidableEq I]

set_option maxHeartbeats 1500000 in
theorem connected_effective_expectation_le_simultaneous_eligibility
    {X Q : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ls : List I) (hN : ls.Nodup)
    (bare : X → Q → I → Bool) (order : X → Q → List I)
    (score : X → (Q → Option I) → ℝ)
    (hScore : ∀ x y, |score x y| ≤ 1) :
    let f := fun x E => score x (fun q => orderedCoreWinner E (bare x q) (order x q))
    let G : Set X := {x | ∀ i ∈ ls, ∃ q, bare x q i = true}
    (∀ E, Integrable (fun x => f x E) μ) →
    (∀ E, (∃ i ∈ ls, i ∉ E) → (∫ x, f x E ∂μ) = 0) →
    MeasurableSet G →
    |∫ x, f x ls.toFinset ∂μ| ≤ (2:ℝ)^ls.length * (μ G).toReal := by
  classical
  intro f G hInt hZero hG
  let U (x : X) := mixedGateDifference ls (f x) ∅
  let C : ℝ := (2:ℝ)^ls.length
  have hIU : Integrable U μ := iter_integrable_gateDifference μ f hInt ls ∅
  have hCorner := mixedGateDifference_eq_top_corner ls hN (fun T => ∫ x, f x T ∂μ)
    hZero ∅ (by simp)
  rw [Finset.empty_union,← integral_mixedGateDifference μ f hInt] at hCorner
  have hLocal (x : X) : |U x| ≤ G.indicator (fun _ => C) x := by
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]
      exact abs_mixedGateDifference_le (fun y => hScore x _) ls ∅
    · have hNeg : ¬ ∀ i ∈ ls, ∃ q, bare x q i = true := hx
      push_neg at hNeg
      obtain ⟨i,hi,hNo⟩ := hNeg
      have hDead (q : Q) : bare x q i = false := Bool.eq_false_iff.mpr (hNo q)
      have h0 : U x = 0 :=
        effective_multiworld_gate_difference_support (bare x) (order x) (score x) ls ∅ i hi hDead
      rw [h0,abs_zero,indicator_of_not_mem hx]
  have hJ : Integrable (G.indicator (fun _ : X => C)) μ :=
    (integrable_const C).indicator hG
  have hAbs := norm_integral_le_integral_norm U (μ := μ)
  rw [Real.norm_eq_abs] at hAbs
  simp only [Real.norm_eq_abs] at hAbs
  have hMon := integral_mono hIU.abs hJ hLocal
  have hLast : (∫ x, G.indicator (fun _ : X => C) x ∂μ) = C*(μ G).toReal := by
    rw [integral_indicator hG,integral_const]
    simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
    ring
  calc
    _ = |∫ x, U x ∂μ| := congrArg abs hCorner.symm
    _ ≤ _ := hAbs.trans (hMon.trans_eq hLast)

end
end JSP960.TrueFourCycle

