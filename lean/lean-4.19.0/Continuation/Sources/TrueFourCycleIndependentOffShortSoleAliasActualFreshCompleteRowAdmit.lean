module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshReplayRecognition
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- On the raw fixed positive words produced by a compatible
physical trunk, the exact full incident fresh row lands in the
original short selector. In particular the row-price at the
whole accepted prefix does not assume admission of restored tips. -/
theorem off_short_actual_complete_fresh_row_subset
    (N d k a b L B : ℕ) (G : Graph) (base : Offer)
    (shared : Bool) (e : Edge) (W V : DegreeGateWord) (x y : ℕ)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hWL : W.length=k+1+a) (hVL : V.length=k+1+b)
    (hNe : W≠V) (hCut : ∀ i,DegreeGateSharedIndex W V i↔i<k+1)
    (hW : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none W)
    (hV : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none V)
    (hEW : degreeGateWordEnd e W=canonicalEdge x y)
    (hEV : degreeGateWordEnd e V=canonicalEdge x y)
    (hOne : (offNativePairFootprint e W V).card+1=3+k+a+b)
    (hl : B≤k) (ha : a≤L) (hb : b≤L)
    (hJ : k+1+a+b≤offShortReleaseCutoff L N) (hd : offShortReleaseCutoff L N<d)
    (hBit : decide ((W[k]?).map Prod.snd=(V[k]?).map Prod.snd)=shared) :
    offShortActualCompleteFreshTipRow (liveProposals (physicalCompleteOffers N) G) e W V x y ⊆
      offShortActualFreshSelected N d k a b L B G base shared := by
  intro z hz
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hInc,hOut⟩ := Finset.mem_filter.mp hτ
  obtain ⟨hLive,hEdge⟩ := Finset.mem_filter.mp hInc
  have he' : canonicalEdge x y∈τ.edges := hEdge
  let t := degreeGateThird (canonicalEdge x y) τ
  have hT : t∈faceVerts τ := by
    unfold t degreeGateThird
    split_ifs <;> simp [faceVerts]
  obtain ⟨hOKW,hOKV⟩ := off_short_actual_fresh_tip_replacement T d e (canonicalEdge x y) W V τ
    hW hV (by omega) (by omega) hEW hEV hLive he' ⟨t,hT,hOut⟩
  have hm := (degree_gate_direct_roster_spec T d e none W τ).mpr hOKW
  have hn := (degree_gate_direct_roster_spec T d e none V τ).mpr hOKV
  have hNative : (e,(W,V),τ)∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G := by
    apply Finset.mem_biUnion.mpr
    refine ⟨e,he,Finset.mem_image.mpr ⟨((W,τ),(V,τ)),?_,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hn⟩,
      fun h=>hNe (congrArg Prod.fst h),rfl,hWL,hVL,hCut⟩
  have hFresh := off_short_actual_fresh_selector_from_replayed_object N d k a b (2*L+1) G base
    (e,(W,V),τ) hNative (hEW.trans hEV.symm) hOne
    (by rw [hEW]; exact hT) (by rw [hEW]; exact hOut) (by omega)
  apply Finset.mem_map.mpr
  refine ⟨⟨(e,(W,V),τ),hNative⟩,?_,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hl,ha,hb,hJ,hFresh,hBit⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
