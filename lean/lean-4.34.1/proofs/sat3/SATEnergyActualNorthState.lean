module

public import SATEnergyActualRoundMass
@[expose] public section

/-!
# Fit the real clock records into the North relay state without assuming dynamics

The actual three mass functions satisfy all pointwise range inputs in
the existing analytic relay theorem. Regularity and exact soft mass
hold almost surely; totalization only changes the version on a null
set. The true bare arm law then proves the stationary scalar rows.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

def trueRoundA (p : WholeHalf) := (bareArmValue (actualArm p true)).val
def trueRoundD (p : WholeHalf) := (bareArmValue (actualArm p false)).val

theorem trueRoundA_measurable : Measurable trueRoundA :=
  (measurable_subtypeVal.comp bareArmValue_meas).comp (measurable_fst.comp (measurable_pi_apply 1))

theorem trueRoundD_measurable : Measurable trueRoundD :=
  (measurable_subtypeVal.comp bareArmValue_meas).comp (measurable_snd.comp (measurable_pi_apply 1))

theorem rawRootSoft_measurable (δ : UnitInterval) (i : Fin 3) : Measurable (rawRootSoft δ i) := by
  apply Measurable.ennreal_toReal
  exact (physicalRoundInput δ).measurable_coe
    (((isolatedHardRead_measurable i) (measurableSet_singleton _)).prod MeasurableSet.univ)

theorem rawRootVacancy_measurable (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    Measurable (rawRootVacancy δ i t) :=
  ((physicalRoundInput δ).measurable_coe (actualVacancyEvent_measurable i t)).ennreal_toReal

theorem rawRootOldFalse_measurable (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    Measurable (rawRootOldFalse δ i t) :=
  ((physicalRoundInput δ).measurable_coe (actualOldFalseEvent_measurable i t)).ennreal_toReal

theorem rawRootAsk_measurable (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) :
    Measurable (rawRootAsk δ i t b) :=
  ((physicalRoundInput δ).measurable_coe (actualAskEvent_measurable i t b)).ennreal_toReal

def validRoundEnv (δ : UnitInterval) (i : Fin 3) (p : WholeHalf) : Prop :=
  goodBare p ∧ rawRootSoft δ i p = fieldC (trueRoundA p) (trueRoundD p)

theorem validRoundEnv_measurable (δ : UnitInterval) (i : Fin 3) :
    MeasurableSet {p | validRoundEnv δ i p} := by
  have hf : Measurable (fun p => fieldC (trueRoundA p) (trueRoundD p)) := by
    unfold fieldC fieldW
    exact (trueRoundA_measurable.mul trueRoundD_measurable).div
      ((trueRoundA_measurable.add trueRoundD_measurable).sub (trueRoundA_measurable.mul trueRoundD_measurable))
  exact goodBare_measurable.inter (measurableSet_eq_fun (rawRootSoft_measurable δ i) hf)

theorem validRoundEnv_ae (δ : UnitInterval) (i : Fin 3) :
    ∀ᵐ p ∂wholeBareLaw,validRoundEnv δ i p :=
  goodBare_ae.and (rawRootSoft_exact δ i)

def actualNorthRound (δ : UnitInterval) (i : Fin 3) (t : ℕ) : NorthRoundState WholeHalf where
  A p := if validRoundEnv δ i p then trueRoundA p else 1
  D p := if validRoundEnv δ i p then trueRoundD p else 1
  soft p := if validRoundEnv δ i p then rawRootVacancy δ i t p else 0
  oldFalse p := if validRoundEnv δ i p then rawRootOldFalse δ i t p else 0
  measA := Measurable.ite (validRoundEnv_measurable δ i) trueRoundA_measurable measurable_const
  measD := Measurable.ite (validRoundEnv_measurable δ i) trueRoundD_measurable measurable_const
  measSoft := Measurable.ite (validRoundEnv_measurable δ i) (rawRootVacancy_measurable δ i t) measurable_const
  measOldFalse := Measurable.ite (validRoundEnv_measurable δ i) (rawRootOldFalse_measurable δ i t) measurable_const
  armA p := by
    by_cases h : validRoundEnv δ i p
    · rw [ite_eq_left h]
      exact ⟨bareArm_pos_of_interior (actualArm p true) (actualArm_interior h.1.2 true),
        (bareArmValue (actualArm p true)).property.2⟩
    · simp [h]
  armD p := by
    by_cases h : validRoundEnv δ i p
    · rw [ite_eq_left h]
      exact ⟨bareArm_pos_of_interior (actualArm p false) (actualArm_interior h.1.2 false),
        (bareArmValue (actualArm p false)).property.2⟩
    · simp [h]
  softRange p := by
    by_cases h : validRoundEnv δ i p
    · simp only [h,ite_true]
      have hb := (rawRootVacancy_budget δ i t p).trans_eq h.2
      exact ⟨ENNReal.toReal_nonneg, hb |> le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)⟩
    · norm_num [h,fieldC,fieldW]
  falseRange p := by
    by_cases h : validRoundEnv δ i p
    · simp only [h,ite_true]
      have hb := (rawRootVacancy_budget δ i t p).trans_eq h.2
      exact ⟨ENNReal.toReal_nonneg,by linarith⟩
    · norm_num [h,fieldC,fieldW]

def actualNorthAsk (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) (p : WholeHalf) : ℝ :=
  if validRoundEnv δ i p then rawRootAsk δ i t b p else 0

theorem actualNorthAsk_measurable (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) :
    Measurable (actualNorthAsk δ i t b) :=
  Measurable.ite (validRoundEnv_measurable δ i) (rawRootAsk_measurable δ i t b) measurable_const

theorem actualNorthAsk_range (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) (p : WholeHalf) :
    actualNorthAsk δ i t b p ∈ Set.Icc 0 ((actualNorthRound δ i t).C p) := by
  have hs := ((actualNorthRound δ i t).softRange p).2
  by_cases h : validRoundEnv δ i p
  · rw [actualNorthAsk,ite_eq_left h]
    change (actualNorthRound δ i t).soft p ≤ (actualNorthRound δ i t).C p at hs
    rw [show (actualNorthRound δ i t).soft p = rawRootVacancy δ i t p by
      change (if validRoundEnv δ i p then _ else _) = _
      rw [ite_eq_left h]] at hs
    exact ⟨ENNReal.toReal_nonneg,(rawRootAsk_le_vacancy δ i t b p).trans hs⟩
  · rw [actualNorthAsk,ite_eq_right h]
    exact ⟨le_rfl,((actualNorthRound δ i t).C_pos p).le⟩

theorem actualNorthRound_bareLaw (δ : UnitInterval) (i : Fin 3) (t : ℕ) :
    Measure.map (actualNorthRound δ i t).twoBare wholeBareLaw =
      Response.SAT.independent NorthRoundState.barePrior NorthRoundState.barePrior := by
  have h : (actualNorthRound δ i t).twoBare =ᵐ[wholeBareLaw] (fun p => windowArms 0 (p 1)) := by
    filter_upwards [validRoundEnv_ae δ i] with p hp
    apply Prod.ext
    · apply Subtype.ext
      simp [NorthRoundState.twoBare,actualNorthRound,hp,trueRoundA,actualArm,windowArms,rawRead,windowField]
    · apply Subtype.ext
      simp [NorthRoundState.twoBare,actualNorthRound,hp,trueRoundD,actualArm,windowArms,rawRead,windowField]
  rw [Measure.map_congr h]
  exact wholeBareLaw_readArms 0

#print axioms actualNorthRound
#print axioms actualNorthAsk_range
#print axioms actualNorthRound_bareLaw
end Response.SATModel.EnergyBridge
