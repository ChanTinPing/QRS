module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshLeadingStopped
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offShortFreshActualRootSelected (N d k a b L B : ℕ) (G : Graph) (base : Offer)
    (shared : Bool) (e : CutEdge G) : Finset DegreeGateHostMarkedObject :=
  (offShortActualFreshSelected N d k a b L B G base shared).filter (fun z=>z.1=e.val)

def offShortFreshActualFixedRootKeys (N d k a b L B : ℕ) (G : Graph) (base : Offer)
    (shared : Bool) (e : CutEdge G) : Finset (DegreeGateWord×DegreeGateWord) :=
  (offShortFreshActualRootSelected N d k a b L B G base shared e).image (fun z=>z.2.1)

/-- The fixed original root and ordered pair of literal words
identify the exact complete fresh row. This is an equality of
original marked objects; no copies of a grafted mark are erased. -/
theorem off_short_actual_fresh_complete_row_eq_fibre
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (e : CutEdge G) (W V : DegreeGateWord)
    (hAdmit :
      let T := liveProposals (physicalCompleteOffers N) G
      let f := degreeGateWordEnd e.val W
      offShortActualCompleteFreshTipRow T e.val W V f.1 f.2 ⊆
        offShortActualFreshSelected N d k a b L B G base shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    let f := degreeGateWordEnd e.val W
    offShortActualCompleteFreshTipRow T e.val W V f.1 f.2 =
      (offShortFreshActualRootSelected N d k a b L B G base shared e).filter
        (fun z=>z.2.1=(W,V)) := by
  intro T f
  ext z
  constructor
  · intro hz
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hAdmit (Finset.mem_map.mpr ⟨τ,hτ,rfl⟩),rfl⟩,rfl⟩
  · intro hz
    obtain ⟨hz,hWords⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz,hRoot⟩ := Finset.mem_filter.mp hz
    have h := off_short_actual_fresh_selected_mem_complete_row N d k a b L B G base shared z hz
    have hW := congrArg Prod.fst hWords
    have hV := congrArg Prod.snd hWords
    simpa only [hW,hV,hRoot] using h

/-- Exact finite same-root grouping. The full positive word pair,
not just its final edge, is the name partition key. Hence there is
one signed leading contribution h per pair after row restoration. -/
theorem off_short_actual_fresh_root_group_complete_rows
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (e : CutEdge G) (dial : ℝ)
    (hAdmit : ∀ w∈offShortFreshActualFixedRootKeys N d k a b L B G base shared e,
      let T := liveProposals (physicalCompleteOffers N) G
      let f := degreeGateWordEnd e.val w.1
      offShortActualCompleteFreshTipRow T e.val w.1 w.2 f.1 f.2 ⊆
        offShortActualFreshSelected N d k a b L B G base shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    (∑ z∈offShortFreshActualRootSelected N d k a b L B G base shared e,
      degreeGateNativeMarkedCoefficient N d G 1 dial z) =
      ∑ w∈offShortFreshActualFixedRootKeys N d k a b L B G base shared e,
        let f := degreeGateWordEnd e.val w.1
        ∑ z∈offShortActualCompleteFreshTipRow T e.val w.1 w.2 f.1 f.2,
          degreeGateNativeMarkedCoefficient N d G 1 dial z := by
  intro T
  let A := offShortFreshActualRootSelected N d k a b L B G base shared e
  let P := offShortFreshActualFixedRootKeys N d k a b L B G base shared e
  have hMaps : ∀ z∈A,z.2.1∈P := fun z hz=>Finset.mem_image_of_mem _ hz
  rw [←Finset.sum_fiberwise_of_maps_to hMaps]
  apply Finset.sum_congr rfl
  intro w hw
  dsimp only [T]
  rw [off_short_actual_fresh_complete_row_eq_fibre N d k a b L B G base shared e
    w.1 w.2 (hAdmit w hw)]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
