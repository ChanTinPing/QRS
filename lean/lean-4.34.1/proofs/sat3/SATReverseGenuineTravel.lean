module

public import SATReverseTruePoissonStep
public import SATEnergyActualEndpointCavity
@[expose] public section

/-! A label-free travel test on the actual finite warning windows. Index
zero asks only for a soft root; one step adds an opposite-slot mark and
reads the continuing warning in the very same decoded child. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory ProbabilityTheory Filter Response.ER
open Response.SATModel.EnergyBridge

namespace Response.SATModel.ReverseReport

def softRoot (r : MarkedPath) : Prop :=
  completeLocalSafe r [] true ∧ completeLocalSafe r [] false

def takeChild (a : HalfAddress) (r : MarkedPath) : MarkedPath :=
  shiftedHalfHistory (bareFromHistory r) r a

theorem takeChild_measurable (a : HalfAddress) : Measurable (takeChild a) := by
  apply Measurable.of_eval
  intro d
  exact ((wholeChild_measurable a).comp bareFromHistory_measurable).prodMk
    ((Measurable.of_discrete (f := subAddressCode a)).comp
      (measurable_snd.comp (measurable_pi_apply (d+1))))

theorem localSafe_measurable (s : Bool) : MeasurableSet {r | completeLocalSafe r [] s} :=
  measurableSet_setOfPred.mpr (completeLocalSafe_measurable [] s)

theorem softRoot_measurable : MeasurableSet {r | softRoot r} :=
  (localSafe_measurable true).inter (localSafe_measurable false)

def travelSet : ℕ → Set MarkedPath
  | 0 => {r | softRoot r}
  | n+1 => {r | softRoot r ∧ ∃ (j : ℕ) (b : Bool),
      j < (actualArm (bareFromHistory r) true).1 ∧
        warningRead r [(true,j,!b)] = true ∧ takeChild (true,j,b) r ∈ travelSet n}

theorem travelSet_measurable (n : ℕ) : MeasurableSet (travelSet n) := by
  induction n with
  | zero => exact softRoot_measurable
  | succ n ih =>
    rw [show travelSet (n+1) = {r | softRoot r} ∩
      ⋃ j : ℕ, ⋃ b : Bool, {r : MarkedPath | j < (actualArm (bareFromHistory r) true).1} ∩
        ({r | warningRead r [(true,j,!b)] = true} ∩ takeChild (true,j,b) ⁻¹' travelSet n) by
      ext r
      simp [travelSet]]
    exact softRoot_measurable.inter (MeasurableSet.iUnion (fun j => MeasurableSet.iUnion
      fun b => (measurableSet_lt measurable_const
        ((actualArm_count_measurable true).comp bareFromHistory_measurable)).inter
        (((warningRead_measurable _) (measurableSet_singleton _)).inter
          (ih.preimage (takeChild_measurable _)))))

theorem travelSet_soft (n : ℕ) : travelSet n ⊆ {r | softRoot r} := by
  cases n with
  | zero => exact subset_rfl
  | succ n => exact fun _ h => h.1

theorem softRoot_ae_halfSoft :
    ∀ᵐ p ∂wholeBareLaw,{r | softRoot r} =ᵐ[halfFullKernel p] halfSoftEvent (0 : Fin 3) := by
  filter_upwards [halfFullKernel_owns_bare,halfFullKernel_coherent,halfFullKernel_local]
    with p hb hc hl
  filter_upwards [hb,hc,hl] with r hr ht hw
  rw [show (r ∈ halfSoftEvent (0 : Fin 3)) = (finiteWarningRead 1 r ∈ trueSoftCodes p) from
    propext (isolatedSoft_iff_window_one p r 0 hr ht hw)]
  have he (s : Bool) : completeLocalSafe r [] s ↔ codeSafe p s (finiteWarningRead 1 r) := by
    unfold completeLocalSafe codeSafe finiteWarningRead
    rw [show walkHalves (r 0).1 [] = p from hr]
    simp only [List.nil_append]
    have hside (j : ℕ) (b : Bool) :=
      warningRead_eq_window (fun d => (ht d).2) [(s,j,b)] (d:=1) (by rfl)
    simp only [hside]
  exact (he true).and (he false)

/-- Measurable genuine soft-travel mass. The outer minimum is an a.e.
totalization, so the physical Poisson bound can use an everywhere
dominated representative without a null-set assumption at later reads. -/
def genuineTravel (n : ℕ) (p : WholeHalf) : ℝ :=
  min (bareRound.C p) ((halfFullKernel p) (travelSet n)).toReal

theorem genuineTravel_measurable (n : ℕ) : Measurable (genuineTravel n) :=
  bareRound.measC.min ((halfFullKernel.measurable_coe (travelSet_measurable n)).ennreal_toReal)

theorem genuineTravel_range (n : ℕ) (p : WholeHalf) :
    genuineTravel n p ∈ Set.Icc 0 (bareRound.C p) :=
  ⟨le_min (bareRound.C_range p).1 ENNReal.toReal_nonneg,min_le_left _ _⟩

theorem genuineTravel_exact (n : ℕ) :
    ∀ᵐ p ∂wholeBareLaw,genuineTravel n p = ((halfFullKernel p) (travelSet n)).toReal := by
  filter_upwards [softRoot_ae_halfSoft,actualConditionalSoft_mass (0 : Fin 3),
    validRoundEnv_ae (⟨0,by norm_num,by norm_num⟩ : UnitInterval) (0 : Fin 3)]
    with p he ha hv
  have hp := measure_mono (μ := halfFullKernel p) (travelSet_soft n)
  rw [measure_congr he,ha] at hp
  have hC : bareRound.C p = fieldC (bareArmValue (actualArm p true)).val
        (bareArmValue (actualArm p false)).val := by
    have hv0 : validRoundEnv (0 : UnitInterval) (0 : Fin 3) p := hv
    simp [bareRound,noAssignments,NorthRoundState.C,actualNorthRound,hv0,trueRoundA,trueRoundD]
  refine min_eq_right ?_
  have hy : 0 ≤ fieldC (bareArmValue (actualArm p true)).val (bareArmValue (actualArm p false)).val :=
    hC ▸ (bareRound.C_range p).1
  rw [hC,← ENNReal.toReal_ofReal hy]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hp

/-- Re-rooting is an exact read of the original sampled history. -/
theorem takeChild_assembled (p : WholeHalf) (r : ChildHistoryFamily p)
    (c : PhysicalChildIndex p) (hb : ∀ d,(r c d).1 = indexedPhysicalHalf p c) :
    takeChild (physicalChildAddress p c) (assembledHalf p r) = r c :=
  shiftedAssembly_recovers p r c hb

#print axioms genuineTravel_exact
#print axioms takeChild_assembled
end Response.SATModel.ReverseReport
