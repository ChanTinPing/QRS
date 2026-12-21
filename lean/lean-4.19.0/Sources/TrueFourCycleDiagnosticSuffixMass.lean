module

public import TrueFourCyclePaidChainMeasure
@[expose] public section

/-! A fixed paid-coordinate chamber is charged once across the
diagnostic prefix and the abstract suffix. Product measure is used
only for declared disjoint *unread* coordinate lanes, after fixing
the charged clocks; there is no conditioning on a conforming history. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.OffPathTiming
open scoped BigOperators ENNReal
noncomputable section

theorem pinned_split_sections_weighted_upper
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite ρ]
    {E : Set (X × (Y × Z))} (hE : MeasurableSet E)
    (K : Set X) (hK : MeasurableSet K)
    (L : X → Set Y) (R : X → Set Z)
    (wL wR : X → ℝ≥0∞) (hWL : Measurable wL) (hWR : Measurable wR)
    (bL bR : ℝ≥0∞)
    (hOrder : ∀ x, x ∉ K → Prod.mk x ⁻¹' E = ∅)
    (hCover : ∀ x ∈ K, Prod.mk x ⁻¹' E ⊆ L x ×ˢ R x)
    (hL : ∀ x ∈ K, ν (L x) ≤ bL*wL x)
    (hR : ∀ x ∈ K, ρ (R x) ≤ bR*wR x) :
    (μ.prod (ν.prod ρ)) E ≤
      (bL*bR) * (μ.withDensity (fun x => wL x*wR x)) K := by
  apply pinned_sections_weighted_upper μ (ν.prod ρ) hE hK (fun x => wL x*wR x)
    (hWL.mul hWR) (bL*bR) hOrder
  intro x hx
  calc
    _ ≤ (ν.prod ρ) (L x ×ˢ R x) := measure_mono (hCover x hx)
    _ = ν (L x) * ρ (R x) := Measure.prod_prod _ _
    _ ≤ (bL*wL x) * (bR*wR x) := mul_le_mul' (hL x hx) (hR x hx)
    _ = _ := by ac_rfl

theorem true_cut_paid_chain_with_abstract_suffix
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Y) (ρ : Measure Z) [SFinite ν] [SFinite ρ]
    (D : ℝ) (hD : 0 < D) (m : ℕ) (old : Finset (Fin m))
    {E : Set ((Fin m → ℝ) × (Y × Z))} (hE : MeasurableSet E)
    (L : (Fin m → ℝ) → Set Y) (R : (Fin m → ℝ) → Set Z)
    (bL bR : ℝ≥0∞)
    (hOrder : ∀ x : Fin m → ℝ, ¬ StrictMono x → Prod.mk x ⁻¹' E = ∅)
    (hCover : ∀ x : Fin m → ℝ, StrictMono x → Prod.mk x ⁻¹' E ⊆ L x ×ˢ R x)
    (hL : ∀ x : Fin m → ℝ, StrictMono x → ν (L x) ≤ bL * ∏ j ∈ old, weightENN D (x j))
    (hR : ∀ x : Fin m → ℝ, StrictMono x → ρ (R x) ≤
      bR * ∏ j ∈ Finset.univ \ old, weightENN D (x j)) :
    ((Measure.pi (fun _ : Fin m => clockMeasure)).prod (ν.prod ρ)) E ≤
      (bL*bR) * ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  apply true_cut_paid_chain_mass_upper (ν.prod ρ) D hD m hE (bL*bR) hOrder
  intro x hx
  calc
    _ ≤ (ν.prod ρ) (L x ×ˢ R x) := measure_mono (hCover x hx)
    _ = ν (L x) * ρ (R x) := Measure.prod_prod _ _
    _ ≤ (bL * ∏ j ∈ old, weightENN D (x j)) *
        (bR * ∏ j ∈ Finset.univ \ old, weightENN D (x j)) :=
      mul_le_mul' (hL x hx) (hR x hx)
    _ = _ := by
      rw [show (bL * ∏ j ∈ old, weightENN D (x j)) *
        (bR * ∏ j ∈ Finset.univ \ old, weightENN D (x j)) =
        (bL*bR) * ((∏ j ∈ Finset.univ \ old, weightENN D (x j)) *
          (∏ j ∈ old, weightENN D (x j))) by ac_rfl,
        Finset.prod_sdiff (Finset.subset_univ old)]

end
end JSP960.TrueFourCycle
