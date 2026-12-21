module

public import SATEnergyActualSharedWordPalm
public import SATEnergyNamedPhysicalPorts
@[expose] public section

/-! Genuine vertex- and clause-rooted marked worlds, not rebuilt
independently at different observation depths. Both biased worlds
push to their own actual complete-word laws, then to the *same*
signed incoming edge intensity at any fixed depth. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

abbrev SignedClauseWorld := LiteralEdgeWorld×(Fin 3→Bool)

def defaultSignedEdge (d : ℕ) : SignedLiteralEdgeReport d :=
  (false,(fun k =>
      let z := readBareShape k.val (phantomWindow k.val)
      (z,z,z)),false,false)

def actualVariableDegree (w : RootVariableWorld) : ℕ :=
  (originalSignArm w.1 false).1+(originalSignArm w.1 true).1

theorem actualVariableDegree_measurable : Measurable actualVariableDegree :=
  ((countedDegreeNat_measurable.comp (originalSignArm_measurable false)).comp measurable_fst).add
    ((countedDegreeNat_measurable.comp (originalSignArm_measurable true)).comp measurable_fst)

def actualVariableNamedWorldLaw : Measure (RootVariableWorld×ℕ) :=
  namedPhysicalPorts rootedVariableMarkedLaw actualVariableDegree

def actualClauseNamedWorldLaw : Measure (SignedClauseWorld×ℕ) :=
  namedPhysicalPorts (ENNReal.ofReal Boundary.density • actualClauseSignedWordBase) (fun _=>3)

def actualVariableNamedRead (d : ℕ) : RootVariableWorld×ℕ→AtWordPort (SignedLiteralEdgeReport d) :=
  readNamedPhysicalPort (actualVariableSignedWord d) (defaultWordPort (defaultSignedEdge d))

def actualClauseNamedRead (d : ℕ) : SignedClauseWorld×ℕ→AtWordPort (SignedLiteralEdgeReport d) :=
  readNamedPhysicalPort (actualClauseSignedWord d) (defaultWordPort (defaultSignedEdge d))

theorem actualVariableNamedRead_measurable (d : ℕ) : Measurable (actualVariableNamedRead d) :=
  readNamedPhysicalPort_measurable (actualVariableSignedWord_measurable d) _

theorem actualClauseNamedRead_measurable (d : ℕ) : Measurable (actualClauseNamedRead d) :=
  readNamedPhysicalPort_measurable (actualClauseSignedWord_measurable d) _

theorem actualVariableNamedRead_word (d : ℕ) :
    Measure.map (actualVariableNamedRead d) actualVariableNamedWorldLaw =
      atWordPortLaw (actualVariableSignedWordLaw d) :=
  namedPhysicalPorts_project rootedVariableMarkedLaw (actualVariableSignedWord_measurable d) _

theorem actualClauseNamedRead_word (d : ℕ) :
    Measure.map (actualClauseNamedRead d) actualClauseNamedWorldLaw =
      atWordPortLaw (actualClauseSignedWordLaw d) := by
  have h := namedPhysicalPorts_project (ENNReal.ofReal Boundary.density • actualClauseSignedWordBase)
    (actualClauseSignedWord_measurable d) (defaultWordPort (defaultSignedEdge d))
  rw [Measure.map_smul _ (actualClauseSignedWord_measurable d).aemeasurable] at h
  exact h

theorem actualVariableNamedRead_label (d : ℕ) :
    Measure.map (atPortLabel ∘ actualVariableNamedRead d) actualVariableNamedWorldLaw =
      (3*ENNReal.ofReal Boundary.density) • signedActualEdgeLaw d := by
  rw [← Measure.map_map (measurable_of_countable _) (actualVariableNamedRead_measurable d),
    actualVariableNamedRead_word,atWordPort_map,actualVariableSigned_socket]

theorem actualClauseNamedRead_label (d : ℕ) :
    Measure.map (atPortLabel ∘ actualClauseNamedRead d) actualClauseNamedWorldLaw =
      (3*ENNReal.ofReal Boundary.density) • signedActualEdgeLaw d := by
  rw [← Measure.map_map (measurable_of_countable _) (actualClauseNamedRead_measurable d),
    actualClauseNamedRead_word,atWordPort_map,actualClauseSigned_socket]

theorem actualNamedWorld_rootSizes :
    (∀ᵐ w ∂actualVariableNamedWorldLaw,w.2<actualVariableDegree w.1) ∧
    (∀ᵐ w ∂actualClauseNamedWorldLaw,w.2<3) :=
  ⟨namedPhysicalPorts_ignore_invalid _ actualVariableDegree_measurable,
    namedPhysicalPorts_ignore_invalid _ (measurable_const : Measurable (fun _ : SignedClauseWorld=>(3:ℕ)))⟩

#print axioms actualVariableNamedRead_word
#print axioms actualClauseNamedRead_word
#print axioms actualVariableNamedRead_label
#print axioms actualClauseNamedRead_label
end Response.SATModel.EnergyBridge
