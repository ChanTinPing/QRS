module

public import TrueFourCycleIndependentOffShortActualGivenChainCompatibility
public import TrueFourCycleIndependentOffShortActualOrientationRawEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Reverse direction on an actual local port and its compatible
true backwards chain. This constructs an entry of the actual
oriented signed union, not a pair in an enlarged raw roster. -/
theorem off_short_actual_clean_back_chain_gives_oriented_entry
    (N d B L J a b : ℕ) (G : Graph) (base σ τ : Offer)
    (e f : CutEdge G) (hSort : ∀ j : CutEdge G,j.val.1≤j.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (j j' : Edge) (U V : DegreeGateWord)
    (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let W := (σ,j)::U
    let V' := (σ,j')::V
    let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val W V')
    let P := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
    let A := offShortActualOneOrientedCell N d D.length B L J G base τ e hSort
    offNativeTrunkChain hw f D e →
    B≤D.length → D.length+1+a+b≤J → a≤L → b≤L →
    U.length=a → V.length=b →
    DegreeGateWordOfferOK T f.val (d-D.length) W τ →
    DegreeGateWordOfferOK T f.val (d-D.length) V' τ →
    W≠V' → ¬DegreeGateSharedIndex W V' 1 →
    offShortTrueNonnested τ W V' →
    s.2.card=2+W.length+(V'.length-1) →
    (∀ i,¬offFreshActualBadLabelAt s (D.map OffNativeTrunkStep.move) i) →
    (e.val,(P++W,P++V'),τ)∈A∪A.map offNativeSwapMarks.toEmbedding := by
  intro T hw W V' s P A hD hB hJ ha hb hu hv hW hV hNe hCut hNN hCard hClean
  have h₁ : f.val.1∈s.2 := by simp [s,offNativePairFootprint]
  have h₂ : f.val.2∈s.2 := by simp [s,offNativePairFootprint]
  have hσ : faceVerts σ⊆s.2 := by
    intro x hx
    change x∈offNativePairFootprint f.val ((σ,j)::U) V'
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_union_left _ hx
  have hOrig : offShortOriginalAdmitted T e.val d D.length τ (P++W) (P++V') := by
    simpa only [P,W,V',OffShortRawParts.leftWord,OffShortRawParts.rightWord,
      List.append_assoc,List.singleton_append] using
      (off_short_clean_relaxed_pair_is_original hw D s e σ τ j j' U V d hD
        h₁ h₂ hSort hσ hClean hW hV hCut).2.2
  have hZero := (off_short_actual_given_chain_compatibility_iff N d G base τ e f hSort he W V' D
    hD hOrig hNe (by simp [W]) hW.1 hCard.le).mpr ⟨hCard,hClean,hNN⟩
  apply off_short_ordered_admitted_is_literal_or_swap N d D.length B L J G base τ e hSort
    (P++W) (P++V') he hOrig _ (fun h=>hNe (List.append_cancel_left h)) hZero.2 hZero.1
  unfold OffShortInjectiveNativeWindow
  have hLen : P.length=D.length := by simp [P]
  simp only [List.length_append,hLen,W,V',List.length_cons,hu,hv]
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
