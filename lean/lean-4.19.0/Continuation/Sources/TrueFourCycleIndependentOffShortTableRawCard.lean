module

public import TrueFourCycleIndependentOffShortActualWeightedPorts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Once raw admission and distinctness are known, original zero
deficiency is a literal physical footprint cardinality test, so no
statement about the fallback table value enters the kept roster. -/
theorem off_short_actual_zero_table_iff_raw_card
    (N d k : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (W V : DegreeGateWord)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hA : offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G) e.val d k τ W V)
    (hne : W≠V) :
    (offShortActualFootprintTable N d k G base τ e hSort W V).fullZero ↔
      (offNativePairFootprint e.val W V).card=2+W.length+(V.length-(k+1)) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let z : DegreeGateHostMarkedObject := (e.val,(W,V),τ)
  have hz := off_short_admitted_words_in_literal_sector N d k G e.val τ W V he hA hne
  let M := offNativeSelectedMarkLift N d W.length V.length (k+1) G base z hz
  let C := degreeGateLayers T (degreeGateCoverStart e.val.1 e.val.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start e.val.1 e.val.2 base) d
  have hTyped : degreeGateTyped C T :=
    degree_gate_layers_typed (degreeGateCoverStart e.val.1 e.val.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hUniq := degree_gate_unique_top_layers T e.val.1 e.val.2 base d
  have hC := off_native_pair_formal_vertices_card C hs hUniq T hTyped
    (degreeGateBirthParent M.t) (degreeGateBirthParent M.u)
    (C.live M.t M.ht).1 (C.live M.u M.hu).1 (k+1)
  have hP := off_short_native_pair_painted_footprint C hs T hTyped M.t M.u M.ht M.hu
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent M.t) (C.live M.t M.ht).1=W :=
    congrArg Prod.fst M.addrLeft
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent M.u) (C.live M.u M.hu).1=V :=
    congrArg Prod.fst M.addrRight
  dsimp only at hC hP
  rw [hW,hV] at hC hP
  have hp : degreeGatePaintEdge C.φ (0,1)=e.val := by
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart e.val.1 e.val.2 base) T
      (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart e.val.1 e.val.2 base) T
      (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact Prod.ext (min_eq_left (hSort e)) (max_eq_right (hSort e))
  rw [hp] at hP
  obtain ⟨hFull,hPaint⟩ := off_short_actual_footprint_table_full N d k G base τ e hSort W V hz
  unfold OffShortNativeFootprintData.fullZero
  rw [hFull,hPaint]
  change (offShortFormalPairSupport C hs M.t M.u M.ht M.hu).card-
    ((offShortFormalPairSupport C hs M.t M.u M.ht M.hu).image C.φ).card=0 ↔ _
  have hCard := hC hA.2.2
  change (offShortFormalPairSupport C hs M.t M.u M.ht M.hu).card=2+W.length+(V.length-(k+1)) at hCard
  change (offShortFormalPairSupport C hs M.t M.u M.ht M.hu).image C.φ=
    offNativePairFootprint e.val W V at hP
  have hLe : ((offShortFormalPairSupport C hs M.t M.u M.ht M.hu).image C.φ).card ≤
      (offShortFormalPairSupport C hs M.t M.u M.ht M.hu).card := Finset.card_image_le
  rw [hCard,hP] at hLe ⊢
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
