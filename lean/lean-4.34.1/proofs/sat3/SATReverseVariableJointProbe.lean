module

public import SATReverseVariablePanelKernel
public import SATEnergyRestoredPositiveNamedColour
@[expose] public section

/-! Joint law, not just the whole-word marginal. The edge used to
condition the continuation and the distinguished position in the
word have exactly the same displayed colour. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory Set
open Response.SATModel.EnergyBridge Response.SATModel.CensusReturn
namespace Response.SATModel.ReverseReport

def signPositiveWord (d : ℕ) (s : Bool) (x : AtWordPort (SignedLiteralEdgeReport d)) :=
  if s then x else negativeFromPositiveNamedWord d x

theorem signPositiveWord_actual (d : ℕ) (s : Bool) (w : RootVariableWorld)
    (i : Fin w.1.1.1) :
    let p := actualVariableNamedRead d (w,w.1.2.1+i.val)
    atPortLabel (signPositiveWord d s p)=(s,(atPortLabel p).2) := by
  intro p
  let l := actualVariableArmWord d false w
  let r := actualVariableArmWord d true w
  have hk : w.1.2.1+i.val<(actualVariableSignedWord d w).1 := by
    change w.1.2.1+i.val<w.1.2.1+w.1.1.1
    exact Nat.add_lt_add_left i.isLt _
  have he : p=⟨joinSignedWords l r,Fin.natAdd l.1 i⟩ := by
    unfold p actualVariableNamedRead readNamedPhysicalPort
    dsimp only
    rw [dite_eq_left hk]
    rfl
  rw [he]
  have hp : atPortLabel (⟨joinSignedWords l r,Fin.natAdd l.1 i⟩ : AtWordPort (SignedLiteralEdgeReport d)) =
      (true,r.2 i) := by
    change Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport d)
      (fun j : Fin l.1=>(false,l.2 j)) (fun j : Fin r.1=>(true,r.2 j)) (Fin.natAdd l.1 i)=_
    exact @Fin.addCases_right l.1 r.1 (fun _=>SignedLiteralEdgeReport d) _ _ i
  rw [hp]
  cases s
  · refine (congrArg atPortLabel (negativeFromPositiveNamedWord_join d l r i)).trans ?_
    change Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport d)
      (fun j : Fin r.1=>(false,r.2 j)) (fun j : Fin l.1=>(true,l.2 j)) (Fin.castAdd l.1 i)=_
    exact @Fin.addCases_left r.1 l.1 (fun _=>SignedLiteralEdgeReport d) _ _ i
  · exact hp

def labelledPanelProbe (d : ℕ) (s : Bool)
    (f : SignedLiteralEdgeReport d → AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (i : ℕ) (u : LiteralEdgeWorld) :=
  f (s,literalEdgeReport d u)
      (readPanelAt d s (panelOfEdge d (literalEdgeReport d u))
        (variableReadPanel d (u.1.1,u.2.1)) i)

theorem labelledPanelProbe_measurable (d : ℕ) (s : Bool)
    (f : SignedLiteralEdgeReport d → AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (i : ℕ) : Measurable (labelledPanelProbe d s f i) := by
  let _ : MeasurableSingletonClass (ArmPanel d) := countedReport_singleton
  let G := fun z : LiteralEdgeReport d × StarPanel d =>
    f (s,z.1) (readPanelAt d s (panelOfEdge d z.1) z.2 i)
  have hV : Measurable (variableReadPanel d) := measurable_swap.comp
    ((starPanel_measurable d).comp ((recoverBareStar_measurable.comp measurable_fst).prodMk measurable_snd))
  exact (measurable_of_countable G).comp ((literalEdgeReport_measurable d).prodMk
    (hV.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))))

theorem labelledPanelProbe_restore (d : ℕ) (s : Bool)
    (f : SignedLiteralEdgeReport d → AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (n : ℕ) (i : Fin (n+1)) :
    ∀ᵐ z ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure,
      restoredPositiveWordProbe d ((fun z=>f (atPortLabel z) z) ∘ signPositiveWord d s) n i z=
        ∫⁻ r,labelledPanelProbe d s f i.val (restoredBareOfLayer n z,r)
          ∂clauseLegalMeasure (restoredBareOfLayer n z) := by
  filter_upwards [restoredPositiveNamedColour_actual d n i] with z hz
  unfold restoredPositiveWordProbe
  apply lintegral_congr_ae
  filter_upwards [hz] with r hr
  let w := restoredLayerVarWorld n i (z,r)
  let p := actualVariableNamedRead d (w,z.2.1+i.val)
  let q := literalEdgeReport d (restoredBareOfLayer n z,r)
  have hpos : w.1.1.1=n+1 ∧ w.1.2.1=z.2.1 := by
    unfold w
    rw [restoredLayerVarWorld_eq]
    exact ⟨rfl,rfl⟩
  let j : Fin w.1.1.1 := ⟨i.val,hpos.1.symm ▸ i.isLt⟩
  have hp : atPortLabel (signPositiveWord d s p)=(s,q) := by
    have h := signPositiveWord_actual d s w j
    dsimp only [j] at h
    rw [hpos.2] at h
    change atPortLabel p=(true,q) at hr
    change atPortLabel (signPositiveWord d s p)=(s,(atPortLabel p).2) at h
    rw [hr] at h
    exact h
  change f (atPortLabel (signPositiveWord d s p)) (signPositiveWord d s p)=
    f (s,q) (signPositiveWord d s (visiblePositivePort d (inputPanel d z.1.1 r.2)
      ((restoredBareOfLayer n z).1,r.1) i.val))
  rw [hp]
  exact congrArg (fun t=>f (s,q) (signPositiveWord d s t))
    (visiblePositivePort_restored d n i z r).symm

theorem signedNativePalm (d : ℕ) (s : Bool)
    (f : SignedLiteralEdgeReport d → AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞) :
    (∫⁻ p,nativePositiveWordTotal d ((fun z=>f (atPortLabel z) z) ∘ signPositiveWord d s) p ∂wholeStarLaw)=
    ENNReal.ofReal Response.SATModel.Boundary.rate *
      ∫⁻ w,∫⁻ p,f (s,literalEdgeReport d w) p ∂variablePanelKernel d s
        (panelOfEdge d (literalEdgeReport d w)) (w.1.1,w.2.1) ∂rootedClauseWarningLaw := by
  simp_rw [variablePanelKernel_edge]
  have hsum := edge_uniform_address_unfold (labelledPanelProbe_measurable d s f)
  unfold labelledPanelProbe at hsum
  rw [actualPositiveWordPalm_full,hsum]
  congr 1
  apply tsum_congr
  intro n
  congr 1
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.2 (labelledPanelProbe_restore d s f n)] with z hz
  exact Finset.sum_congr rfl (fun i _=>hz i)

#print axioms signedNativePalm
end Response.SATModel.ReverseReport
