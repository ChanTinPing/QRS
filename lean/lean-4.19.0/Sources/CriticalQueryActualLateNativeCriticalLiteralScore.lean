module

public import CriticalQueryActualLateNativeCriticalEnergyExponent
public import BookJointSurvivalOriginalDeletionMaximum
@[expose] public section

/-! This optional semantic wrapper spells out the original removal
generator in terms of `greedyMean`, with the two queries evaluated
on the resulting terminal graph, not on its hidden priorities. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO Reference
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.RankPermutation JSP960.BookSingleSurvival.HistoryExpectation
open scoped Classical Topology
noncomputable section

def literalDeletionTerminal (n : ℕ) (z : OriginalRank n) : Graph :=
  actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) z

theorem native_rank_pathMean_eq_true_greedy (n : ℕ) (f : Graph→ℝ) :
    pathMean (nativeFiniteOutcomeLaw (nativeRankSampleLaw n)) (fun z=>f (literalDeletionTerminal n z))=
      greedyMean (physicalCompleteOffers n) f (n.choose 2) (physicalCompleteGraph n) := by
  let P := nativeRankSampleLaw n
  have hMean (s : OriginalRank n→ℝ) : pathMean (nativeFiniteOutcomeLaw P) s=JSP960.BookSingleSurvival.PrefixMixture.mean P s := by
    unfold pathMean JSP960.BookSingleSurvival.PrefixMixture.mean
    simp only [nativeFiniteOutcomeLaw,ite_mul,zero_mul]
    rw [←Finset.sum_filter,show univ.filter (fun x=>x∈P.outcomes)=P.outcomes by ext; simp]
  have hLen : (physicalCompleteGraph n).length=n.choose 2 := by
    change (physicalCompleteEdges n).toList.length=_
    rw [Finset.length_toList,physicalCompleteEdges_card]
  rw [hMean]
  let T := physicalCompleteOffers n
  have hp := rankOutcome_mean_eq_greedy (Fintype.equivFin (OfferType T.toList)).symm
    (Finset.nodup_toList T) (physicalCompleteGraph n) (completeInitial_nodup n) f (n.choose 2) hLen.le
  exact hp.trans (congrArg (fun U : Finset Offer=>greedyMean U f (n.choose 2)
    (physicalCompleteGraph n)) (Finset.toList_toFinset T))

def nativeLiteralQ (n : ℕ) (g : Graph) : ℝ :=
  FixedRawHostWindow.mean (physicalSampleHost n g)/((n:ℝ)-1)

def nativeLiteralTunedSize (n : ℕ) (g : Graph) (t : ℝ) : ℕ :=
  ⌊((n:ℝ)-1)/FixedRawHostWindow.mean (physicalSampleHost n g)
      +t*(√(n:ℝ))^(2/3:ℝ)⌋₊

def nativeLiteralTunedValidity (n : ℕ) (g : Graph) (t : ℝ) : Prop :=
  0<n ∧ nativeLiteralTunedSize n g t≤n ∧ 0<nativeLiteralQ n g ∧ nativeLiteralQ n g<1

def nativeLiteralTunedActual (n : ℕ) (g : Graph) (t : ℝ) : FiniteLaw (NativeQueryCanvas n) :=
  if h : nativeLiteralTunedValidity n g t then
    mapLaw (nativeHostHoleLabelledLaw (physicalSampleHost n g) univ
      (nativeLiteralTunedSize n g t) (by simpa only [card_univ,Fintype.card_fin] using h.2.1)
      ⟨0,h.1⟩) (nativeCanvasLift h.2.1)
  else nativeCanvasInvalid n

def nativeLiteralTunedReference (n : ℕ) (g : Graph) (t : ℝ) : FiniteLaw (NativeQueryCanvas n) :=
  if h : nativeLiteralTunedValidity n g t then
    mapLaw (nativeERResidualOrdinalLaw (nativeLiteralTunedSize n g t) (nativeLiteralQ n g)
      h.2.2.1 h.2.2.2) (nativeCanvasLift h.2.1)
  else nativeCanvasInvalid n

private theorem literal_valid_iff (n : ℕ) (z : OriginalRank n) (t : ℝ) :
    nativeLiteralTunedValidity n (literalDeletionTerminal n z) t ↔ NativeTunedValidity n z t :=
  ⟨fun h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h=>⟨h.nonempty,h.fits,h.ratePos,h.rateLtOne⟩⟩

theorem native_literal_actual_kernel_exact (n : ℕ) (z : OriginalRank n) (t : ℝ) :
    nativeLiteralTunedActual n (literalDeletionTerminal n z) t=nativeTunedActualKernel n z t := by
  unfold nativeLiteralTunedActual nativeTunedActualKernel
  by_cases h : NativeTunedValidity n z t
  · rw [dite_eq_left h,dite_eq_left ((literal_valid_iff n z t).mpr h)]
    rfl
  · rw [dite_eq_right h,dite_eq_right (fun h'=>h ((literal_valid_iff n z t).mp h'))]

theorem native_literal_reference_kernel_exact (n : ℕ) (z : OriginalRank n) (t : ℝ) :
    nativeLiteralTunedReference n (literalDeletionTerminal n z) t=nativeTunedReferenceKernel n z t := by
  unfold nativeLiteralTunedReference nativeTunedReferenceKernel
  by_cases h : NativeTunedValidity n z t
  · rw [dite_eq_left h,dite_eq_left ((literal_valid_iff n z t).mpr h)]
    rfl
  · rw [dite_eq_right h,dite_eq_right (fun h'=>h ((literal_valid_iff n z t).mp h'))]

set_option maxHeartbeats 2500000 in
theorem native_literal_terminal_canvas_event_exact (n : ℕ)
    (K : Graph→FiniteLaw (NativeQueryCanvas n)) (E : NativeQueryCanvas n→Prop) :
    eventProb (applyFiniteRandomKernel (nativeFiniteOutcomeLaw (nativeRankSampleLaw n))
      (fun z=>K (literalDeletionTerminal n z))) E =
    greedyMean (physicalCompleteOffers n) (fun g=>eventProb (K g) E)
      (n.choose 2) (physicalCompleteGraph n) := by
  unfold applyFiniteRandomKernel
  rw [native_eventProb_mapLaw_pullback,native_eventProb_join_exact]
  exact native_rank_pathMean_eq_true_greedy n (fun g=>eventProb (K g) E)

def nativeLiteralTerminalEnergy (n : ℕ) (g : Graph) : ℝ :=
  let G := physicalSampleHost n g
  (euclid (fun x=>degreeReal G x-FixedRawHostWindow.mean G))^2

def nativeLiteralEnergyFailure (n : ℕ) : ℝ :=
  greedyMean (physicalCompleteOffers n) (fun g=>bit (t4ClassicalBit
    ((n:ℝ)^((3/2:ℝ)+1/40960)<nativeLiteralTerminalEnergy n g)))
    (n.choose 2) (physicalCompleteGraph n)

theorem native_literal_energy_failure_exact (n : ℕ) :
    nativeLiteralEnergyFailure n=prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n) := by
  unfold nativeLiteralEnergyFailure
  have hLen : (physicalCompleteGraph n).length=n.choose 2 := by
    change (physicalCompleteEdges n).toList.length=_
    rw [Finset.length_toList,physicalCompleteEdges_card]
  rw [←actual_rank_terminal_query_eq_uniform_deletion (physicalCompleteOffers n) _ (completeInitial_nodup n) _ _ hLen.le]
  apply congrArg (prob (nativeRankSampleLaw n))
  funext z
  unfold nativeTunedEnergyBad
  rw [native_critical_energy_gate_at_0795]
  rfl

def nativeLiteralCanvasProbability (n : ℕ) (K : Graph→FiniteLaw (NativeQueryCanvas n))
    (E : NativeQueryCanvas n→Prop) : ℝ :=
  greedyMean (physicalCompleteOffers n) (fun g=>eventProb (K g) E) (n.choose 2) (physicalCompleteGraph n)

set_option maxHeartbeats 3800000 in
theorem native_0795_uniform_deletion_critical_event_bound (t ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : NativeQueryCanvas n→Prop,
      |nativeLiteralCanvasProbability n (fun g=>nativeLiteralTunedActual n g t) E -
       nativeLiteralCanvasProbability n (fun g=>nativeLiteralTunedReference n g t) E|≤
        nativeLiteralEnergyFailure n+ε := by
  filter_upwards [native_0795_annealed_critical_tv_energy_bound t ε hε] with n h
  intro E
  unfold nativeLiteralCanvasProbability
  rw [←native_literal_terminal_canvas_event_exact,←native_literal_terminal_canvas_event_exact]
  simp_rw [native_literal_actual_kernel_exact,native_literal_reference_kernel_exact]
  rw [native_literal_energy_failure_exact]
  change |eventProb (nativeTunedActualMixture n t) E-eventProb (nativeTunedReferenceMixture n t) E|≤_
  have hE := eventTV_of_halfMassL1 (nativeTunedActualMixture n t) (nativeTunedReferenceMixture n t)
    (univ.filter E)
  rw [sum_filter,sum_filter] at hE
  exact hE.trans h

#print axioms native_0795_annealed_critical_tv_given_polynomial_energy
#print axioms native_0795_uniform_deletion_critical_event_bound
#print axioms native_literal_actual_kernel_exact
#print axioms native_literal_reference_kernel_exact
#print axioms native_literal_terminal_canvas_event_exact
end
end JSP960.CriticalQuery.FixedSample

