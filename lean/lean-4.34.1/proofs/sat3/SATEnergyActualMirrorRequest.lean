module

public import SATEnergyActualMirrorEvents
public import SATEnergyActualFalseRequest
@[expose] public section

/-!
# Both literal request directions have the same measured .97 bound

The guarantee is under the actual marked clock, with the same
conditioning and the same entire past in a sample. No assumption of
pairwise independence between the two directions appears.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

theorem read_selected_direction (δ : UnitInterval) (p : WholeHalf) (i : Fin 3) (t : ℕ) (b : Bool)
    (hp : selectedRelayKernelExact δ p) :
    (physicalRoundInput δ) p (actualAskEvent i t b) =
      ((rawChildHistories p).prod (isolatedLabelLaw δ)) (rawDirectionEvent p i t b) /
        ENNReal.ofReal (windowNormalizer p) := by
  unfold physicalRoundInput
  rw [Kernel.prod_apply,Kernel.const_apply]
  exact hp _ (actualAskEvent_measurable _ _ _)

theorem actualDirection_swap (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) :
    ∀ᵐ p ∂wholeStarLaw,
      rawRootAsk δ i t b (gatherStar p.swap) = rawRootAsk δ i t (!b) (gatherStar p) := by
  have he := readWholeStar_ae' (selectedRelayKernel_ae δ)
  have hr := readWholeStar_ae'
    (actualChildren_preserve_ae physicalHalf_all_windows_measurable physicalHalf_all_windows_ae)
  filter_upwards [he,trueStar_swap_law.quasiMeasurePreserving.ae he,hr] with p h0 h1 h2
  unfold rawRootAsk
  rw [read_selected_direction δ _ i t b h1,read_selected_direction δ _ i t (!b) h0,
    swappedStarNormalizer,reflectedRawDirection_mass δ i t b p h2]

theorem actualNorthDirection_same_mean (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    (∫ p,rawRootAsk δ i t true p ∂wholeBareLaw) =
      ∫ p,rawRootAsk δ i t false p ∂wholeBareLaw := by
  have he : (fun p : WholeStar => rawRootAsk δ i t true (gatherStar p)) =ᵐ[wholeStarLaw]
      (fun p => rawRootAsk δ i t false (gatherStar (trueStarSwap p))) := by
    have hm := trueStar_swap_law.quasiMeasurePreserving.ae (actualDirection_swap δ i t true)
    filter_upwards [hm] with p hp
    exact hp
  exact read_integral_swap (read := gatherStar) (μ := wholeBareLaw) (ν := wholeStarLaw)
    (σ := trueStarSwap) ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩
    trueStar_swap_law (rawRootAsk_measurable _ _ _ _) (rawRootAsk_measurable _ _ _ _) he

theorem actualNorthDirection_measured (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) :
    (∫ p,rawRootAsk δ i t b p ∂wholeBareLaw) ≤ δ.val/(2*(1-(97/100:ℝ))) := by
  cases b
  · exact actualNorthFalse_measured δ i t
  · rw [actualNorthDirection_same_mean]
    exact actualNorthFalse_measured δ i t

#print axioms actualNorthDirection_same_mean
#print axioms actualNorthDirection_measured
end Response.SATModel.EnergyBridge
