module

public import SATReverseVariablePanelDecoder
public import SATReverseVariableWholePalm
@[expose] public section

/-! Markov reconstruction from one full variable record, a public
clause panel and an entry sign. Its auxiliary randomness is a single
uniform actual insertion position conditional on the retained arm size. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory Set
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def readPanelAt (d : ℕ) (s : Bool) (c : ClausePanel d) (P : StarPanel d) (i : ℕ) :
    AtWordPort (SignedLiteralEdgeReport d) :=
  let p := readNamedPhysicalPort (panelWord d) (defaultWordPort (defaultSignedEdge d))
    (restorePanel i (addPanel P c),P.2.1+i)
  if s then p else negativeFromPositiveNamedWord d p

def variablePanelMeasure (d : ℕ) (s : Bool) (c : ClausePanel d) (P : StarPanel d) :
    Measure (AtWordPort (SignedLiteralEdgeReport d)) :=
  (((P.1.1+1:ℕ):ℝ≥0∞)⁻¹) • Measure.sum (fun j : Fin (P.1.1+1) =>
    Measure.dirac (readPanelAt d s c P j.val))

theorem variablePanelMeasure_prob (d : ℕ) (s : Bool) (c : ClausePanel d) (P : StarPanel d) :
    IsProbabilityMeasure (variablePanelMeasure d s c P) := by
  constructor
  rw [variablePanelMeasure,_root_.smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ]
  simp only [measure_univ,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

def variablePanelKernel (d : ℕ) (s : Bool) (c : ClausePanel d) :
    Kernel VariableRecord (AtWordPort (SignedLiteralEdgeReport d)) where
  toFun := variablePanelMeasure d s c ∘ variableReadPanel d
  measurable' := by
    let _ : MeasurableSingletonClass (ArmPanel d) := countedReport_singleton
    exact (measurable_of_countable _).comp (measurable_swap.comp ((starPanel_measurable d).comp
      ((recoverBareStar_measurable.comp measurable_fst).prodMk measurable_snd)))

instance variablePanelKernel_markov (d : ℕ) (s : Bool) (c : ClausePanel d) :
    IsMarkovKernel (variablePanelKernel d s c) :=
  ⟨fun u=>variablePanelMeasure_prob d s c (variableReadPanel d u)⟩

def panelOfEdge (d : ℕ) (q : LiteralEdgeReport d) : ClausePanel d :=
  (fun k=>(q.1 k).2,q.2.2)

theorem variablePanelKernel_read (d : ℕ) (s : Bool)
    (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (c : ClausePanel d) (u : VariableRecord) :
    (∫⁻ p,f p ∂variablePanelKernel d s c u) =
    let P := variableReadPanel d u
    (((P.1.1+1:ℕ):ℝ≥0∞)⁻¹ *
      ∑ i : Fin (P.1.1+1), f (readPanelAt d s c P i.val)) := by
  change (∫⁻ p,f p ∂variablePanelMeasure d s c (variableReadPanel d u))=_
  rw [variablePanelMeasure,lintegral_smul_measure,smul_eq_mul,lintegral_sum_measure,tsum_fintype]
  simp only [lintegral_dirac]

theorem variablePanelKernel_edge (d : ℕ) (s : Bool)
    (f : SignedLiteralEdgeReport d → AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (w : LiteralEdgeWorld) :
    (∫⁻ p,f (s,literalEdgeReport d w) p ∂variablePanelKernel d s
      (panelOfEdge d (literalEdgeReport d w)) (w.1.1,w.2.1)) =
    addressAverage (fun i u=>f (s,literalEdgeReport d u)
      (readPanelAt d s (panelOfEdge d (literalEdgeReport d u))
        (variableReadPanel d (u.1.1,u.2.1)) i)) w := by
  rw [variablePanelKernel_read]
  rfl

#print axioms variablePanelKernel_markov
#print axioms variablePanelKernel_edge
end Response.SATModel.ReverseReport
