module

public import SATReverseChildEnvelope
public import SATEnergyNestedActualWordReads
public import SATEnergyWordPortDisintegrate
@[expose] public section

/-! Degree tails at a genuine *socket*, with a cutoff independent
of the label depth. All words are the true native signed words. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

def wordAtDepth (d : ℕ) (s : Bool) :=
  atWordPortLaw ((nativeLiteralWordSides d).law s)

theorem wordAtDepth_finite (d : ℕ) (s : Bool) : IsFiniteMeasure (wordAtDepth d s) := by
  have he := (atWordPort_map ((nativeLiteralWordSides d).law s)).trans
    ((nativeLiteralWordSides d).same s)
  have h := congrArg (fun μ : Measure (SignedLiteralEdgeReport d)=>μ univ) he
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,preimage_univ] at h
  exact ⟨h.trans_lt (nativeLiteralWordSides d).finitePorts.measure_univ_lt_top⟩

theorem true_mark_integral (d : ℕ) (s : Bool) (f : SignalPort d → ℝ≥0∞) :
    (∫⁻ a, ∫⁻ p,f p ∂actualDraw s a ∂realSignedSocketIntensity d) =
      ∫⁻ p,f p ∂wordAtDepth d s := by
  let ν := (nativeLiteralWordSides d).law s
  have hw : wordSocketLaw ν = realSignedSocketIntensity d := (nativeLiteralWordSides d).same s
  have hn : IsFiniteMeasure (wordSocketLaw ν) := by rw [hw]; exact realSignedSocketIntensity_finite _
  let _ : IsMarkovKernel (markContinuationKernel ν) := markContinuation_isMarkov _
  let g := fun p : SignedLiteralEdgeReport d × SignalPort d=>f p.2
  have hg : Measurable g := measurable_of_countable _
  have he := Measure.lintegral_compProd (μ:=wordSocketLaw ν) (κ:=markContinuationKernel ν) hg
  rw [markContinuation_joint,lintegral_map hg (measurable_of_countable _)] at he
  rw [← hw]
  exact he.symm

theorem wordAtDepth_project (d : ℕ) (s : Bool) :
    (wordAtDepth d s).map (projectWordPort (projectSignedReport (Nat.zero_le d))) =
      wordAtDepth 0 s := by
  let r := projectSignedReport (Nat.zero_le d)
  have hr : Measurable r := measurable_of_countable _
  unfold wordAtDepth
  rw [projectWordPort_law hr]
  congr 1
  cases s
  · rw [nativeLiteralWordSides_apply_variable,nativeLiteralWordSides_apply_variable,
      actualVariableSignedWordLaw,actualVariableSignedWordLaw,Measure.map_map
        (rawRead_meas hr) (actualVariableSignedWord_measurable d)]
    exact congrArg (fun f=>rootedVariableMarkedLaw.map f)
      (funext (actualVariableWord_nested 0 d (Nat.zero_le d)))
  · rw [nativeLiteralWordSides_apply_clause,nativeLiteralWordSides_apply_clause,
      actualClauseSignedWordLaw,actualClauseSignedWordLaw,Measure.map_smul,Measure.map_map
        (rawRead_meas hr) (actualClauseSignedWord_measurable d)]
    · rfl
    · exact (rawRead_meas hr).aemeasurable

def rootTail (s : Bool) (D : ℕ) :=
  ∫⁻ p,if D<p.1.1 then (1:ℝ≥0∞) else 0 ∂wordAtDepth 0 s

theorem rootTail_eq (d : ℕ) (s : Bool) (D : ℕ) :
    rootTail s D = ∫⁻ p,if D<p.1.1 then (1:ℝ≥0∞) else 0 ∂wordAtDepth d s := by
  unfold rootTail
  rw [← wordAtDepth_project d s,lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem rootTail_vanish (s : Bool) : Tendsto (rootTail s) atTop (𝓝 0) := by
  let _ := wordAtDepth_finite 0 s
  let F := fun D (p : SignalPort 0)=>if D<p.1.1 then (1:ℝ≥0∞) else 0
  have hl : ∀ᵐ p ∂wordAtDepth 0 s,Tendsto (fun D=>F D p) atTop (𝓝 0) := by
    refine .of_forall fun p=>tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop p.1.1] with D hD
    exact (ite_eq_right (not_lt.mpr hD)).symm
  have h := tendsto_lintegral_of_dominated_convergence (F:=F) (f:=fun _=>0)
    (fun _=>1) (fun _=>measurable_of_countable _)
    (fun _=>.of_forall fun _=>by unfold F;split <;> simp) (by simp) hl
  rw [lintegral_zero] at h
  exact h

#print axioms true_mark_integral
#print axioms rootTail_vanish
end Response.SATModel.ReverseReport
