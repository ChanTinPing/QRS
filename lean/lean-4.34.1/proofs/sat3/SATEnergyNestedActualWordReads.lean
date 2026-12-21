module

public import SATEnergyActualNamedWordWorld
public import SATEnergyCountableReadFiltration
@[expose] public section

/-! The two true named experiments are projective in the *same* root
world. Raising the public depth reveals more within an already sampled
history. It does not sample a new physical occurrence or new warning. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Function
namespace Response.SATModel.EnergyBridge

def projectSignedReport {i j : ℕ} (h : i≤j) : SignedLiteralEdgeReport j→SignedLiteralEdgeReport i :=
  Prod.map id (projectLiteralEdgeReport h)

theorem actualVariableWord_nested (i j : ℕ) (h : i≤j) (w : RootVariableWorld) :
    rawRead (projectSignedReport h) (actualVariableSignedWord j w) = actualVariableSignedWord i w := by
  unfold actualVariableSignedWord projectSignedReport
  rw [Response.SATModel.CensusReturn.rawRead_joinSignedWords]
  rfl

theorem actualClauseWord_nested (i j : ℕ) (h : i≤j) (w : SignedClauseWorld) :
    rawRead (projectSignedReport h) (actualClauseSignedWord j w) = actualClauseSignedWord i w := rfl

theorem readNamedPhysicalPort_project
    {Ω X Y : Type} (f : X→Y) (w : Ω→CountedReport X) (fallback : AtWordPort X) (p : Ω×ℕ) :
    projectWordPort f (readNamedPhysicalPort w fallback p) =
      readNamedPhysicalPort (rawRead f ∘ w) (projectWordPort f fallback) p := by
  by_cases hs : p.2<(w p.1).1
  · have h' : p.2<(rawRead f (w p.1)).1 := hs
    simp only [readNamedPhysicalPort,Function.comp_apply,dite_eq_left hs,dite_eq_left h']
    rfl
  · have h' : ¬p.2<(rawRead f (w p.1)).1 := hs
    simp only [readNamedPhysicalPort,Function.comp_apply,dite_eq_right hs,dite_eq_right h']

theorem defaultSignedEdge_project (i j : ℕ) (h : i≤j) :
    projectSignedReport h (defaultSignedEdge j)=defaultSignedEdge i := rfl

theorem actualVariableNamedRead_nested (i j : ℕ) (h : i≤j) :
    actualVariableNamedRead i = projectWordPort (projectSignedReport h) ∘ actualVariableNamedRead j := by
  funext p
  unfold actualVariableNamedRead
  rw [Function.comp_apply,readNamedPhysicalPort_project]
  have hW : rawRead (projectSignedReport h) ∘ actualVariableSignedWord j = actualVariableSignedWord i :=
    funext (actualVariableWord_nested i j h)
  rw [hW]
  rfl

theorem actualClauseNamedRead_nested (i j : ℕ) (h : i≤j) :
    actualClauseNamedRead i = projectWordPort (projectSignedReport h) ∘ actualClauseNamedRead j := by
  funext p
  unfold actualClauseNamedRead
  rw [Function.comp_apply,readNamedPhysicalPort_project]
  have hW : rawRead (projectSignedReport h) ∘ actualClauseSignedWord j = actualClauseSignedWord i :=
    funext (actualClauseWord_nested i j h)
  rw [hW]
  rfl

theorem projectWordPort_label {X Y : Type} (f : X→Y) (p : AtWordPort X) :
    atPortLabel (projectWordPort f p)=f (atPortLabel p) := rfl

theorem actualVariableLabel_nested (i j : ℕ) (h : i≤j) :
    (atPortLabel ∘ actualVariableNamedRead i) =
      projectSignedReport h ∘ (atPortLabel ∘ actualVariableNamedRead j) := by
  rw [actualVariableNamedRead_nested i j h]
  rfl

theorem actualClauseLabel_nested (i j : ℕ) (h : i≤j) :
    (atPortLabel ∘ actualClauseNamedRead i) =
      projectSignedReport h ∘ (atPortLabel ∘ actualClauseNamedRead j) := by
  rw [actualClauseNamedRead_nested i j h]
  rfl

instance signedActualEdgeLaw_probability (d : ℕ) : IsProbabilityMeasure (signedActualEdgeLaw d) := by
  let _ : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ=1 from measure_univ)⟩
  let _ : IsProbabilityMeasure (probeMeasure fairBitLaw) := inferInstance
  constructor
  rw [signedActualEdgeLaw,Measure.map_apply (signedActualEdgeReport_measurable d) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

instance actualVariableNamedWorld_finite : IsFiniteMeasure actualVariableNamedWorldLaw := by
  constructor
  have h := congrArg (fun μ : Measure (SignedLiteralEdgeReport 0) => μ Set.univ)
    (actualVariableNamedRead_label 0)
  rw [Measure.map_apply ((measurable_of_countable _).comp (actualVariableNamedRead_measurable 0))
    MeasurableSet.univ,Set.preimage_univ,_root_.smul_apply,
    (show signedActualEdgeLaw 0 Set.univ = 1 from measure_univ),smul_eq_mul,mul_one] at h
  rw [h]
  exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top

instance actualClauseNamedWorld_finite : IsFiniteMeasure actualClauseNamedWorldLaw := by
  constructor
  have h := congrArg (fun μ : Measure (SignedLiteralEdgeReport 0) => μ Set.univ)
    (actualClauseNamedRead_label 0)
  rw [Measure.map_apply ((measurable_of_countable _).comp (actualClauseNamedRead_measurable 0))
    MeasurableSet.univ,Set.preimage_univ,_root_.smul_apply,
    (show signedActualEdgeLaw 0 Set.univ = 1 from measure_univ),smul_eq_mul,mul_one] at h
  rw [h]
  exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top

#print axioms actualVariableNamedRead_nested
#print axioms actualClauseNamedRead_nested
#print axioms actualVariableNamedWorld_finite
#print axioms actualClauseNamedWorld_finite
end Response.SATModel.EnergyBridge
