module

public import SATEnergyJointGraftActualEdge
public import SATEnergyActualNamedWordWorld
public import SATEnergyVariableLastMark
@[expose] public section

/-! A whole-edge record gives the literal variable word obtained by
reinstalling this edge in the last physical position of its sign arm.
The decorated word and its chosen position are one deterministic read.
The full Poisson Palm mean will additionally reinsert at the original
uniform position, rather than silently declaring it always last. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

def variableGraftedWorld (w : LiteralEdgeWorld) : RootVariableWorld :=
  let b := recoverDeletedInput w.1
  (appendOpposite b.1 b.2,graftSelectedEdge b.1 b.2 w.2)

theorem variableGraftedWorld_measurable : Measurable variableGraftedWorld := by
  let A : LiteralEdgeWorld→WholeStar×WholeClauseHalf := fun w=>recoverDeletedInput w.1
  have hA : Measurable A := recoverDeletedInput_measurable.comp measurable_fst
  let H : LiteralEdgeWorld→(WholeStar×WholeClauseHalf)×MarkedTriple := fun w=>(A w,w.2)
  have hH : Measurable H := hA.prodMk measurable_snd
  let F : ((WholeStar×WholeClauseHalf)×MarkedTriple)→MarkedPath := fun z=>graftSelectedEdge z.1.1 z.1.2 z.2
  have hF : Measurable F := graftSelectedEdge_joint_measurable
  change Measurable (fun w=>((fun b : WholeStar×WholeClauseHalf=>appendOpposite b.1 b.2) (A w),F (H w)))
  exact (appendOpposite_measurable.comp hA).prodMk (hF.comp hH)

def variableGraftedEntry (w : LiteralEdgeWorld) : ℕ :=
  let b := (recoverDeletedInput w.1).1
  b.2.1+b.1.1

theorem variableGraftedEntry_measurable : Measurable variableGraftedEntry := by
  let R := fun w : LiteralEdgeWorld => (recoverDeletedInput w.1).1
  have hR : Measurable R := measurable_fst.comp (recoverDeletedInput_measurable.comp measurable_fst)
  exact ((countedDegreeNat_measurable.comp measurable_snd).comp hR).add
    ((countedDegreeNat_measurable.comp measurable_fst).comp hR)

def wordFromFullEdgeLast (d : ℕ) (w : LiteralEdgeWorld) : AtWordPort (SignedLiteralEdgeReport d) :=
  actualVariableNamedRead d (variableGraftedWorld w,variableGraftedEntry w)

theorem wordFromFullEdgeLast_measurable (d : ℕ) : Measurable (wordFromFullEdgeLast d) :=
  (actualVariableNamedRead_measurable d).comp (variableGraftedWorld_measurable.prodMk variableGraftedEntry_measurable)

theorem appendedWordLast_label (d : ℕ) (p : WholeStar) (e : WholeClauseHalf) (r : MarkedPath) :
    atPortLabel (actualVariableNamedRead d ((appendOpposite p e,r),p.2.1+p.1.1)) =
      variablePortSymbol d true p.1.1 (appendOpposite p e,r) := by
  have h : p.2.1+p.1.1 < p.2.1+(p.1.1+1) := by omega
  change atPortLabel (if h' : p.2.1+p.1.1 < (actualVariableSignedWord d (appendOpposite p e,r)).1
    then ⟨actualVariableSignedWord d (appendOpposite p e,r),⟨p.2.1+p.1.1,h'⟩⟩
    else defaultWordPort (defaultSignedEdge d))=_
  have h' : p.2.1+p.1.1 < (actualVariableSignedWord d (appendOpposite p e,r)).1 := h
  rw [dite_eq_left h']
  unfold atPortLabel actualVariableSignedWord Response.SATModel.CensusReturn.joinSignedWords
  let j := Fin.last p.1.1
  change Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport d)
    (fun i : Fin p.2.1=>(false,(actualVariableArmWord d false (appendOpposite p e,r)).2 i))
    (fun i : Fin (p.1.1+1)=>(true,(actualVariableArmWord d true (appendOpposite p e,r)).2 i))
    (Fin.natAdd p.2.1 j)=_
  rw [Fin.addCases_right]
  rfl

theorem graftSelectedEdge_reread :
    ∀ᵐ b ∂wholeStarLaw.prod wholeChildPrior.toMeasure,
      literalAppendedEdgeTriple b.1 b.2 ∘ graftSelectedEdge b.1 b.2 =ᵐ[clauseLegalMeasure (appendedOppositeEdgeBare b)] id := by
  filter_upwards [graftSelectedEdge_restore,literalAppendedEdgeTriple_actual] with b hGlue hCut
  let i := literalAppendedEdgeTriple b.1 b.2
  let g := graftSelectedEdge b.1 b.2
  have hi : Measurable i := literalAppendedEdgeTriple_measurable _ _
  have hg : Measurable g := graftSelectedEdge_measurable _ _
  have hs : MeasurableSet {u | (i∘g) u=id u} := ((hi.comp hg).eq measurable_id).setOf
  rw [← hCut]
  apply (ae_map_iff hi.aemeasurable hs).2
  filter_upwards [hGlue] with w hw
  change g (i w)=w at hw
  change i (g (i w))=i w
  rw [hw]

theorem wordFromFullEdgeLast_port_retains_actual_label (d : ℕ) :
    ∀ᵐ b ∂wholeStarLaw.prod wholeChildPrior.toMeasure,
      ∀ᵐ r ∂clauseLegalMeasure (appendedOppositeEdgeBare b),
        atPortLabel (wordFromFullEdgeLast d (appendedOppositeEdgeBare b,r)) =
          signedActualEdgeReport d ((appendedOppositeEdgeBare b,r),true) := by
  filter_upwards [graftSelectedEdge_reread] with b hb
  filter_upwards [hb] with r hr
  unfold wordFromFullEdgeLast variableGraftedWorld variableGraftedEntry
  rw [recoverDeletedInput_of_append,appendedWordLast_label,variablePortSymbol_append_last]
  change literalAppendedEdgeTriple b.1 b.2 (graftSelectedEdge b.1 b.2 r)=r at hr
  rw [hr]

#print axioms appendedWordLast_label
#print axioms wordFromFullEdgeLast_port_retains_actual_label
end Response.SATModel.EnergyBridge
