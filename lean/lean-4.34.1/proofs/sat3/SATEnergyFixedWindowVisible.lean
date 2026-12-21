module

public import SATEnergyFixedWindowCompare
public import SATEnergyActualMarkedEdgeRoot
public import SATEnergyEdgeFullPublicBridge
@[expose] public section

/-! Both orientations use the same edge disintegration.  Remember the
complete bare halves, but among the marks retain only the two port bits.
Prove this is really the public sigma field, not a new reveal. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set
set_option Elab.async false
set_option maxHeartbeats 450000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

def view (s : Bool) (w : LiteralEdgeWorld) : SignedLiteralStream :=
  ⟨fun d => signedActualEdgeReport d (w,s),fun _ _ _ => rfl⟩
theorem view_m (s : Bool) : Measurable (view s) :=
  (Measurable.of_eval fun d => (signedActualEdgeReport_measurable d).comp
    (measurable_id.prodMk measurable_const)).subtype_mk
theorem view_clause (w : SignedClauseWorld) (i : Fin 3) :
    actualClauseNamedStream (w,i.val) = view (w.2 i) (literalClauseFront i w.1) := by
  apply Subtype.ext
  funext d
  change atPortLabel (readNamedPhysicalPort (actualClauseSignedWord d)
    (defaultWordPort (defaultSignedEdge d)) (w,i.val)) = _
  have hi : (w,i.val).2 < (actualClauseSignedWord d (w,i.val).1).1 := i.isLt
  rw [readNamedPhysicalPort,dite_eq_left hi]
  rfl

def bill (f : LiteralEdgeWorld → ℝ) (w : LiteralEdgeWorld) :=
  parameterizedReadMean clauseLegalMeasure literalEdgeBits f (literalEdgeFullPublic w)
theorem bill_m {f : LiteralEdgeWorld → ℝ} (hf : Measurable f) : Measurable (bill f) :=
  (parameterizedReadMean_measurable clauseLegalMeasure literalEdgeBits_measurable hf).comp
    literalEdgeFullPublic_measurable

theorem bill_cond {f : LiteralEdgeWorld → ℝ} (hf : Measurable f) (hu : ∀ w, ‖f w‖≤1)
    (s : Bool) : bill f =ᵐ[rootedClauseWarningLaw]
      rootedClauseWarningLaw[f | Visible (view s)] := by
  obtain ⟨d,hd,hD⟩ := actual_whole_bare_shape_decoder
  let a : Tape → BareTriple × (Bool × Bool) := fun x => liftEntireEdgeReport d (fun i => (x i).2)
  let b : BareTriple × (Bool × Bool) → Tape := fun w n => (s,projectEntireEdgeReport w n)
  have ha : Measurable a := (liftEntireEdgeReport_measurable hd).comp
    (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have hb : Measurable b := Measurable.of_eval fun n =>
    measurable_const.prodMk ((measurable_pi_apply n).comp projectEntireEdgeReport_measurable)
  exact (actual_parameterizedReadMean_condExp clauseBareLaw clauseLegalMeasure
    literalEdgeBits_measurable hf hu).trans
      (condExp_same_of_read_left_inverse_ae rootedClauseWarningLaw
        (fun w => (view s w).val) literalEdgeFullPublic b a literalEdgeFullPublic_measurable hb ha
        rfl (liftEntireEdgeReport_ae hd hD) f).symm

abbrev vHalf (w : LiteralEdgeWorld) :=
  ProbabilityTheory.cond (halfFullKernel w.1.1) (variableBitEvent (literalEdgeBits w).1)
abbrev cHalf (w : LiteralEdgeWorld) :=
  ProbabilityTheory.cond ((halfFullKernel w.1.2.1).prod (halfFullKernel w.1.2.2))
    (clauseBitEvent (literalEdgeBits w).2)
def R (u : MarkedTriple) := (rootWarning u.1,rootWarning u.2.1 && rootWarning u.2.2)
theorem R_m : Measurable R := (rootWarning_measurable.comp measurable_fst).prodMk
  ((measurable_of_finite (fun b : Bool × Bool => b.1 && b.2)).comp
    ((rootWarning_measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (rootWarning_measurable.comp (measurable_snd.comp measurable_snd))))

theorem positive_fibre : ∀ᵐ w ∂rootedClauseWarningLaw,
    (clauseLegalMeasure w.1) (R ⁻¹' {R w.2}) ≠ 0 := by
  have h := bill_cond (f:=fun _ => 1) measurable_const (fun _ => by simp) true
  have hl : Visible (view true) ≤ (inferInstance : MeasurableSpace LiteralEdgeWorld) :=
    (measurable_subtypeVal.comp (view_m true)).comap_le
  rw [condExp_const hl] at h
  filter_upwards [h] with w hw
  intro hz
  change finiteReadMean (clauseLegalMeasure w.1) R (fun _ => 1) (R w.2) = 1 at hw
  simp [finiteReadMean,measureReal_def,hz] at hw

theorem fibre_split : ∀ᵐ w ∂rootedClauseWarningLaw,
    IsProbabilityMeasure (vHalf w) ∧ IsProbabilityMeasure (cHalf w) ∧
    ∀ f : LiteralEdgeWorld → ℝ, bill f w =
      ∫ u, f (w.1,u) ∂(vHalf w).prod (cHalf w) := by
  have he : ∀ᵐ w ∂rootedClauseWarningLaw, ∀ i j : Bool, ¬(i=true ∧ j=true) →
      ProbabilityTheory.cond (clauseLegalMeasure w.1) (variableBitEvent i ×ˢ clauseBitEvent j) =
        (ProbabilityTheory.cond (halfFullKernel w.1.1) (variableBitEvent i)).prod
          (ProbabilityTheory.cond ((halfFullKernel w.1.2.1).prod (halfFullKernel w.1.2.2))
            (clauseBitEvent j)) :=
    (show MeasurePreserving Prod.fst rootedClauseWarningLaw clauseBareLaw from
      ⟨measurable_fst,rootedClauseBare_preserved⟩).quasiMeasurePreserving.ae rootedClause_given_edge_bits
  filter_upwards [positive_fibre,he,actualRootedClause_matches] with w hw h hL
  have hkept : ¬((R w.2).1=true ∧ (R w.2).2=true) := by
    rintro ⟨a,b⟩
    exact hL.1 ⟨a,(Bool.and_eq_true _ _).mp b⟩
  have hr : R ⁻¹' {R w.2} = variableBitEvent (R w.2).1 ×ˢ clauseBitEvent (R w.2).2 := by
    ext u
    exact Prod.ext_iff
  have hpr := ProbabilityTheory.cond_isProbabilityMeasure hw
  rw [hr,h _ _ hkept] at hpr
  have hp : ((vHalf w).prod (cHalf w)) Set.univ = 1 := hpr.measure_univ
  rw [←Set.univ_prod_univ,Measure.prod_prod] at hp
  have hV : vHalf w Set.univ = 0 ∨ vHalf w Set.univ = 1 := IsZeroOrProbabilityMeasure.measure_univ
  have hC : cHalf w Set.univ = 0 ∨ cHalf w Set.univ = 1 := IsZeroOrProbabilityMeasure.measure_univ
  rcases hV with hV|hV
  · simp [hV] at hp
  rcases hC with hC|hC
  · simp [hC] at hp
  refine ⟨⟨hV⟩,⟨hC⟩,fun f => ?_⟩
  change finiteReadMean (clauseLegalMeasure w.1) R (fun u => f (w.1,u)) (R w.2) = _
  rw [finiteReadMean_eq_integral_cond,hr,h _ _ hkept]
  rfl

#print axioms fibre_split
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
