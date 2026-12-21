module

public import SATEnergyActualClausePortSymmetry
public import SATEnergyActualProposalMeasure
public import SATEnergyUnbiasedOnwardBudget
public import SATEnergySplitHighDegreeWords
@[expose] public section

/-! Actual ordered clause words, with all three original literal ports.
Every port gives the signed report of the same unbiased physical edge
law; the total socket intensity is exactly 3*clause density. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Response.ER
namespace Response.SATModel.EnergyBridge

abbrev SignedLiteralEdgeReport (d : ℕ) := Bool × LiteralEdgeReport d

def signedActualEdgeReport (d : ℕ) (w : LiteralEdgeWorld×Bool) : SignedLiteralEdgeReport d :=
  (w.2,literalEdgeReport d w.1)

theorem signedActualEdgeReport_measurable (d : ℕ) : Measurable (signedActualEdgeReport d) :=
  measurable_snd.prodMk ((literalEdgeReport_measurable d).comp measurable_fst)

def signedActualEdgeLaw (d : ℕ) : Measure (SignedLiteralEdgeReport d) :=
  Measure.map (signedActualEdgeReport d) (rootedClauseWarningLaw.prod (probeMeasure fairBitLaw))

def literalClauseFront (i : Fin 3) (w : LiteralEdgeWorld) : LiteralEdgeWorld :=
  Prod.map (literalFront i) (literalFront i) w

def actualClauseSignedWord (d : ℕ) (w : LiteralEdgeWorld×(Fin 3→Bool)) :
    CountedReport (SignedLiteralEdgeReport d) :=
  ⟨3,fun i => signedActualEdgeReport d (literalClauseFront i w.1,w.2 i)⟩

theorem actualClauseSignedWord_measurable (d : ℕ) : Measurable (actualClauseSignedWord d) :=
  (measurable_sigma_mk_of 3).comp (Measurable.of_eval (fun i : Fin 3 =>
    (signedActualEdgeReport_measurable d).comp
      (((literalFront_rooted_preserving i).measurable.comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))))

def actualClauseSignedWordBase : Measure (LiteralEdgeWorld×(Fin 3→Bool)) :=
  rootedClauseWarningLaw.prod (Measure.pi (fun _ : Fin 3=>probeMeasure fairBitLaw))

def actualClauseSignedWordLaw (d : ℕ) :
    Measure (CountedReport (SignedLiteralEdgeReport d)) :=
  ENNReal.ofReal Response.SATModel.Boundary.density •
    Measure.map (actualClauseSignedWord d) actualClauseSignedWordBase

theorem actualClauseSinglePort_preserving (i : Fin 3) :
    MeasurePreserving (fun w : LiteralEdgeWorld×(Fin 3→Bool) => (literalClauseFront i w.1,w.2 i))
      actualClauseSignedWordBase (rootedClauseWarningLaw.prod (probeMeasure fairBitLaw)) := by
  let μ := probeMeasure fairBitLaw
  let : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ=1 from measure_univ)⟩
  exact measurePreserving_pair (literalFront_rooted_preserving i)
    (measurePreserving_eval (μ:=fun _ : Fin 3=>probeMeasure fairBitLaw) i)

theorem actualClauseSigned_socket (d : ℕ) :
    wordSocketLaw (actualClauseSignedWordLaw d) =
      (3*ENNReal.ofReal Response.SATModel.Boundary.density) • signedActualEdgeLaw d := by
  ext S hS
  let g : SignedLiteralEdgeReport d→ℝ≥0∞ := S.indicator 1
  have hg : Measurable g := measurable_const.indicator hS
  change fullWordSocketLaw (actualClauseSignedWordLaw d) S = _
  rw [← lintegral_indicator_one hS,fullWordSocketLaw_read _ hg]
  unfold actualClauseSignedWordLaw
  rw [lintegral_smul_measure,lintegral_map (wordErrors_measurable hg) (actualClauseSignedWord_measurable d)]
  change ENNReal.ofReal Response.SATModel.Boundary.density *
    (∫⁻ w,∑ i : Fin 3,g (signedActualEdgeReport d (literalClauseFront i w.1,w.2 i))
      ∂actualClauseSignedWordBase) = _
  rw [lintegral_finsetSum Finset.univ
    (f:=fun (i : Fin 3) (w : LiteralEdgeWorld×(Fin 3→Bool)) =>
      g (signedActualEdgeReport d (literalClauseFront i w.1,w.2 i)))
    (fun i _ => hg.comp ((signedActualEdgeReport_measurable d).comp (actualClauseSinglePort_preserving i).measurable))]
  have hP (i : Fin 3) :
      (∫⁻ w,g (signedActualEdgeReport d (literalClauseFront i w.1,w.2 i)) ∂actualClauseSignedWordBase)
        = (∫⁻ w,g w ∂signedActualEdgeLaw d) := by
    unfold signedActualEdgeLaw
    rw [lintegral_map hg (signedActualEdgeReport_measurable d)]
    exact (actualClauseSinglePort_preserving i).lintegral_comp (hg.comp (signedActualEdgeReport_measurable d))
  have hI : (∫⁻ w,g w ∂signedActualEdgeLaw d)=signedActualEdgeLaw d S :=
    lintegral_indicator_one hS
  simp_rw [hP,hI]
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,_root_.smul_apply,smul_eq_mul]
  ring

#print axioms actualClauseSinglePort_preserving
#print axioms actualClauseSigned_socket
end Response.SATModel.EnergyBridge
