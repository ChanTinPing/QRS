module

-- Unverified source: same physical raw marginal at time one under the genuine suffix law.
public import TrueFourCycleRawProxyNativeDifference
public import TrueFourCycleNativeTerminalRankTransfer
public import TrueFourCycleSignedRealPivot
public import BookPrivateCavityUnitSupport
@[expose] public section

/-! At time one the true resource marginal is exactly the accepted
prefix's conditional terminal edge probability. The finite rank is
derived from the same suffix rather than from a new random graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped Topology BigOperators Classical
noncomputable section

theorem actual_query_order_on_rank_chamber {d : ℕ} {S : Finset Offer}
    (lab : Fin d≃S) (x : Fin d→ℝ) (p : Fin d≃Fin d)
    (hx : x∈PriorityClockLaw.chamber p) (hUnit : ∀ i,x i≤1) :
    actualQueryOrder lab x=List.ofFn (fun i=>(lab (p i)).val) := by
  let f (i : Fin d) := (lab (p i)).val
  let c := queryClock lab x
  let R (a b : Offer) : Prop := c a<c b
  letI : IsAntisymm Offer R := ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  have hf : Function.Injective f :=
    fun _ _ h=>p.injective (lab.injective (Subtype.ext h))
  have hm : (List.ofFn f).Perm S.toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hf) (Finset.nodup_toList S)).mpr
    intro T
    rw [Finset.mem_toList]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
      exact hi ▸ (lab (p i)).property
    · intro h
      refine List.mem_ofFn.mpr ⟨p.symm (lab.symm ⟨T,h⟩),?_⟩
      simp [f]
  have hP : (actualQueryOrder lab x).Perm (List.ofFn f) :=
    (actualQueryOrder_perm lab x hUnit).trans hm.symm
  have hA : (actualQueryOrder lab x).Pairwise R :=
    openedOrder_sorted (Finset.nodup_toList S) c
      (queryClock_inj lab x (PriorityClockLaw.injective_of_chamber hx)) 1
  have hB : (List.ofFn f).Pairwise R := by
    apply List.pairwise_ofFn.mpr
    intro a b hab
    have hC (i : Fin d) : c (f i) = x (p i) := by
      simp [c,queryClock,rosterClock,f,(lab (p i)).property]
    change c (f a)<c (f b)
    rw [hC,hC]
    exact hx hab
  exact List.eq_of_perm_of_sorted hP hA hB

theorem raw_proxy_full_at_one_is_terminal_conditional (T : Finset Offer) (G : Graph) (e : Edge) :
    rawResourceMarginal (liveProposals T G) G e 1 =
      mean (suffixLaw T G) (fun w=>pind (e∈suffixTerminal T G w)) := by
  let S := (suffixCatalog T G).toFinset
  let d := Fintype.card (OfferType (suffixCatalog T G))
  let lab : Fin d≃S := c4SuffixLabel T G
  let μ : Measure (Fin d→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  have hS : S=liveProposals T G := by
    unfold S suffixCatalog
    exact Finset.toList_toFinset _
  rw [←hS,←physicalRootFunction_mean lab G e 1]
  let F (x : Fin d→ℝ) :=
    pind (e∈(scan G (c4PhaseOrder (fun i=>(lab i).val) x)).1)
  have hAE : physicalRootFunction lab G e 1=ᵐ[μ]F := by
    filter_upwards [iid_clock_coordinates_unit (I:=Fin d),
      PriorityClockLaw.ae_injective (I:=Fin d) clockMeasure] with x hU hI
    have hP : x∈⋃ p : Fin d≃Fin d,PriorityClockLaw.chamber p := by
      rw [PriorityClockLaw.chamber_partition (Equiv.refl (Fin d))]
      exact hI
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hP
    have hA := actual_query_order_on_rank_chamber lab x p hp (fun i=>(hU i).2)
    have hB := phase_order_on_priority_chamber (fun i=>(lab i).val) x p hp
    unfold F physicalRootFunction offSurvival
    change pind (e∈(scan G (actualQueryOrder lab x)).1)=_
    rw [hA,hB]
  unfold rootMean
  rw [integral_congr_ae hAE]
  apply integral_priority_with_label lab
  intro p x hx
  unfold F suffixTerminal terminalGraph
  rw [phase_order_on_priority_chamber (fun i=>(lab i).val) x p hx]
  rfl

theorem native_raw_proxy_full_at_one_is_conditional (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (e : Edge) :
    nativeRawProxyFull n h e 1 =
      mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
        (fun w=>pind (e∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) :=
  raw_proxy_full_at_one_is_terminal_conditional _ _ _

#print axioms native_raw_proxy_full_at_one_is_conditional
end
end JSP960.TrueFourCycle
