module

public import SATEnergyActualSoftReflectionLaw
public import SATEnergyActualNorthState
@[expose] public section

/-!
# The actual synchronous clock state is calibrated for the .97 relay estimate

The old soft mass is invariant under the physical exchange of the
two finite signed Poisson lists. Its proof uses the same coupled
entire-clock input law and permutation of addresses, not stationarity
of a hypothetical dynamic independent-layer ansatz.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

theorem trueStar_swap_law : MeasurePreserving Prod.swap wholeStarLaw wholeStarLaw :=
  Measure.measurePreserving_swap

theorem readWholeStar_ae {P : WholeHalf → Prop} (hm : MeasurableSet {p | P p})
    (h : ∀ᵐ p ∂wholeBareLaw,P p) :
    ∀ᵐ p ∂wholeStarLaw,P (gatherStar p) :=
  (ae_map_iff gatherStar_measurable.aemeasurable hm).mp (by rwa [wholeStar_builds_bareLaw])

theorem swappedStarNormalizer (p : WholeStar) :
    windowNormalizer (gatherStar p.swap) = windowNormalizer (gatherStar p) := by
  change fieldW (trueRoundD (gatherStar p)) (trueRoundA (gatherStar p)) =
    fieldW (trueRoundA (gatherStar p)) (trueRoundD (gatherStar p))
  unfold fieldW
  ring

theorem readWholeStar_ae' {P : WholeHalf → Prop} (h : ∀ᵐ p ∂wholeBareLaw,P p) :
    ∀ᵐ p ∂wholeStarLaw,P (gatherStar p) := by
  exact (show MeasurePreserving gatherStar wholeStarLaw wholeBareLaw from
      ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩).quasiMeasurePreserving.ae h

theorem physicalVacancy_swap (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    ∀ᵐ p ∂wholeStarLaw,
      rawRootVacancy δ i t (gatherStar p.swap) = rawRootVacancy δ i t (gatherStar p) := by
  have hm := readWholeStar_ae' (rawOffVacancy_mass δ i t)
  have hGood := readWholeStar_ae goodBare_measurable goodBare_ae
  have hChild := readWholeStar_ae'
    (actualChildren_preserve_ae physicalHalf_all_windows_measurable physicalHalf_all_windows_ae)
  filter_upwards [hm,trueStar_swap_law.quasiMeasurePreserving.ae hm,hGood,hChild] with p h0 h1 hg hc
  have he := swappedRawOffVacancy_mass δ i t p hc
  rw [h0,h1,swappedStarNormalizer] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (visibleOneNormalizer_pos _ hg).le] at hr
  exact mul_right_cancel₀ (visibleOneNormalizer_pos _ hg).ne' hr

theorem actualNorthRound_swap (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    let T := actualNorthRound δ i t
    ∀ᵐ p ∂wholeStarLaw,T.C (gatherStar p.swap) = T.C (gatherStar p) ∧
      T.U (gatherStar p.swap) = T.V (gatherStar p) ∧ T.soft (gatherStar p.swap) = T.soft (gatherStar p) := by
  let T := actualNorthRound δ i t
  have hv := readWholeStar_ae (validRoundEnv_measurable δ i) (validRoundEnv_ae δ i)
  filter_upwards [hv,trueStar_swap_law.quasiMeasurePreserving.ae hv,physicalVacancy_swap δ i t] with p hp hps hs
  have hA : T.A (gatherStar p.swap) = T.D (gatherStar p) := by
    change (if validRoundEnv δ i (gatherStar p.swap) then _ else _) =
      (if validRoundEnv δ i (gatherStar p) then _ else _)
    rw [ite_eq_left hps,ite_eq_left hp]
    rfl
  have hD : T.D (gatherStar p.swap) = T.A (gatherStar p) := by
    change (if validRoundEnv δ i (gatherStar p.swap) then _ else _) =
      (if validRoundEnv δ i (gatherStar p) then _ else _)
    rw [ite_eq_left hps,ite_eq_left hp]
    rfl
  change T.C (gatherStar p.swap) = T.C (gatherStar p) ∧
      T.U (gatherStar p.swap) = T.V (gatherStar p) ∧ T.soft (gatherStar p.swap) = T.soft (gatherStar p)
  constructor
  · unfold NorthRoundState.C
    rw [hA,hD]
    unfold fieldC fieldW
    congr 1 <;> ring
  constructor
  · unfold NorthRoundState.U NorthRoundState.V
    rw [hA,hD]
    unfold fieldU fieldV fieldW
    congr 1; ring
  · change (if validRoundEnv δ i (gatherStar p.swap) then _ else _) =
      (if validRoundEnv δ i (gatherStar p) then _ else _)
    rw [ite_eq_left hps,ite_eq_left hp,hs]

section Transport
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {ν : Measure X} {μ : Measure Ω} {read : X → Ω} {σ : X ≃ᵐ X}

theorem read_integral_swap (hr : MeasurePreserving read ν μ) (hσ : MeasurePreserving σ ν ν)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : (fun x => g (read x)) =ᵐ[ν] (fun x => f (read (σ x)))) :
    (∫ x,g x ∂μ) = ∫ x,f x ∂μ := by
  have h₁ : (∫ x,g x ∂μ) = ∫ x,g (read x) ∂ν := by
    rw [← hr.map_eq]
    exact integral_map hr.measurable.aemeasurable hg.aestronglyMeasurable
  have h₂ : (∫ x,f x ∂μ) = ∫ x,f (read x) ∂ν := by
    rw [← hr.map_eq]
    exact integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable
  exact h₁.trans ((integral_congr_ae he).trans ((hσ.integral_comp' (fun x => f (read x))).trans h₂.symm))
end Transport

def trueStarSwap : WholeStar ≃ᵐ WholeStar := MeasurableEquiv.prodComm

set_option maxHeartbeats 800000 in
theorem calibrated_from_wholeStar_swap (T : NorthRoundState WholeHalf)
    (hb : Measure.map T.twoBare wholeBareLaw =
      Response.SAT.independent NorthRoundState.barePrior NorthRoundState.barePrior)
    (hs : ∀ᵐ p ∂wholeStarLaw,T.C (gatherStar p.swap) = T.C (gatherStar p) ∧
      T.U (gatherStar p.swap) = T.V (gatherStar p) ∧ T.soft (gatherStar p.swap) = T.soft (gatherStar p)) :
    T.Calibrated wholeBareLaw := by
  refine ⟨T.mean_bareRow wholeBareLaw hb,T.mean_stationary_U wholeBareLaw hb,fun n => ?_⟩
  let f : WholeHalf → ℝ := fun p => (T.C p-T.soft p)*(T.U p)^n
  let g : WholeHalf → ℝ := fun p => (T.C p-T.soft p)*(T.V p)^n
  have hf : Measurable f := (T.measC.sub T.measSoft).mul (T.measU.pow_const _)
  have hV : Measurable T.V := by
    unfold NorthRoundState.V fieldV fieldW
    exact ((measurable_const.sub T.measD).mul T.measA).div
      ((T.measA.add T.measD).sub (T.measA.mul T.measD))
  have hg : Measurable g := (T.measC.sub T.measSoft).mul (hV.pow_const _)
  have he : (fun p : WholeStar => g (gatherStar p)) =ᵐ[wholeStarLaw]
      (fun p => f (gatherStar (trueStarSwap p))) := by
    filter_upwards [hs] with p hp
    change (T.C (gatherStar p)-T.soft (gatherStar p))*(T.V (gatherStar p))^n =
      (T.C (gatherStar p.swap)-T.soft (gatherStar p.swap))*(T.U (gatherStar p.swap))^n
    rw [hp.1,hp.2.1,hp.2.2]
  exact read_integral_swap (read := gatherStar) (μ := wholeBareLaw) (ν := wholeStarLaw)
    (σ := trueStarSwap) ⟨gatherStar_measurable,wholeStar_builds_bareLaw⟩
    trueStar_swap_law hf hg he

theorem actualNorthRound_calibrated (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    (actualNorthRound δ i t).Calibrated wholeBareLaw :=
  calibrated_from_wholeStar_swap (actualNorthRound δ i t)
    (actualNorthRound_bareLaw δ i t) (actualNorthRound_swap δ i t)

#print axioms physicalVacancy_swap
#print axioms actualNorthRound_calibrated
end Response.SATModel.EnergyBridge
