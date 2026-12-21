module

public import CriticalQueryActualLateNativeCriticalNominalFromEdgeScale
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

def nativeLiteralFixedSizeActual (n : ℕ) (g : Graph) (k : ℕ) : FiniteLaw (NativeQueryCanvas n) :=
  if h : 0<n ∧ k≤n then
    mapLaw (nativeHostHoleLabelledLaw (physicalSampleHost n g) univ k
      (by simpa only [card_univ,Fintype.card_fin] using h.2) ⟨0,h.1⟩) (nativeCanvasLift h.2)
  else nativeCanvasInvalid n

def nativeLiteralFixedSizeReference (n : ℕ) (g : Graph) (k : ℕ) : FiniteLaw (NativeQueryCanvas n) :=
  if h : k≤n ∧ 0<nativeLiteralQ n g ∧ nativeLiteralQ n g<1 then
    mapLaw (nativeERResidualOrdinalLaw k (nativeLiteralQ n g) h.2.1 h.2.2) (nativeCanvasLift h.1)
  else nativeCanvasInvalid n

set_option maxHeartbeats 800000 in
theorem native_literal_fixed_size_actual_exact (n : ℕ) (z : OriginalRank n) (k : ℕ) :
    nativeLiteralFixedSizeActual n (literalDeletionTerminal n z) k=nativeAdaptiveActualKernel n z k := rfl

set_option maxHeartbeats 800000 in
theorem native_literal_fixed_size_reference_exact (n : ℕ) (z : OriginalRank n) (k : ℕ) :
    nativeLiteralFixedSizeReference n (literalDeletionTerminal n z) k=nativeAdaptiveReferenceKernel n z k := rfl

set_option maxHeartbeats 1400000 in
/-- Deterministic critical sample size at the nominal center, with the
reference still using the observed mean-degree edge probability. -/
theorem native_0795_uniform_deletion_nominal_critical_given_edge_precision (t : ℝ)
    (hM : nativeNominalEdgePrecision) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ E : NativeQueryCanvas n→Prop,
      |nativeLiteralCanvasProbability n
        (fun g=>nativeLiteralFixedSizeActual n g (nativeNominalCriticalSize n t)) E -
       nativeLiteralCanvasProbability n
        (fun g=>nativeLiteralFixedSizeReference n g (nativeNominalCriticalSize n t)) E|≤ε := by
  intro ε hε
  let k := fun (n : ℕ) (_ : OriginalRank n)=>nativeNominalCriticalSize n t
  have hT : Tendsto (fun n=>halfMassL1 (nativeAdaptiveActualMixture k n) (nativeAdaptiveReferenceMixture k n))
      atTop (𝓝 0) := native_0795_nominal_size_actual_density_tv_given_edge_precision t hM
  filter_upwards [hT.eventually (eventually_le_nhds hε)] with n h
  intro E
  unfold nativeLiteralCanvasProbability
  rw [←native_literal_terminal_canvas_event_exact,←native_literal_terminal_canvas_event_exact]
  simp_rw [native_literal_fixed_size_actual_exact,native_literal_fixed_size_reference_exact]
  change |eventProb (nativeAdaptiveActualMixture k n) E-eventProb (nativeAdaptiveReferenceMixture k n) E|≤_
  have hE := eventTV_of_halfMassL1 (nativeAdaptiveActualMixture k n) (nativeAdaptiveReferenceMixture k n)
    (univ.filter E)
  simpa only [eventProb,←sum_filter] using hE.trans h

#print axioms native_0795_uniform_deletion_nominal_critical_given_edge_precision
end
end JSP960.CriticalQuery.FixedSample

