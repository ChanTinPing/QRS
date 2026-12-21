module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshGraftAllowed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Actual backward-to-positive-key inverse. For a real local
wheel with one alias, a clean legal reverse word keeps just that
alias. The completed key is in the original selected Finset as
soon as a genuinely fresh eligible name exists on the full pair. -/
theorem off_short_fresh_actual_reverse_key_mem
    (N d L B a b k : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (e f : CutEdge G) (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G)))
    (σ : Offer) (s t : Edge) (W V : DegreeGateWord)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset)
    (hLen : D.length=k) (hWlen : W.length=a) (hVlen : V.length=b)
    (hBreak : ¬DegreeGateSharedIndex ((σ,s)::W) ((σ,t)::V) 1)
    (hNe : (σ,s)::W≠(σ,t)::V)
    (hB : B≤k) (hA : a≤L) (hC : b≤L)
    (hJ : k+1+a+b≤offShortReleaseCutoff L N) (hd : offShortReleaseCutoff L N<d)
    (hBit : decide (s=t)=shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let A : DegreeGateWord := (σ,s)::W
    let C : DegreeGateWord := (σ,t)::V
    let U := offNativePairFootprint f.val A C
    let S : OffFreshBackwardState G := (f,U)
    let P := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
    offNativeTrunkChain hw f D e →
    degreeGateAllowedWord T f.val none A →
    degreeGateAllowedWord T f.val none C →
    U.card+1=3+a+b →
    (∀ j,¬offFreshActualBadLabelAt S (D.map OffNativeTrunkStep.move) j) →
    ∀ x y,degreeGateWordEnd f.val A=canonicalEdge x y →
      degreeGateWordEnd f.val C=canonicalEdge x y →
    (offShortActualCompleteFreshTipRow T e.val (P++A) (P++C) x y).Nonempty →
      (P++A,P++C)∈offShortFreshActualFixedRootKeys N d k a b L B G base shared e := by
  intro T hw A C U S P hChain hAW hCV hOne hClean x y hE₁ hE₂ hNon
  obtain ⟨hp,hPA,hPC⟩ := off_short_fresh_clean_actual_graft_is_allowed hw hSort e f D hChain
    σ s t W V hAW hCV hClean
  have hP : P.length=k := by simpa [P] using hLen
  let raw : OffShortRawParts := ⟨P,σ,s,t,W,V⟩
  have hCut := (off_short_exact_cut_iff_local_break raw).mpr hBreak
  have hCut' : ∀ i,DegreeGateSharedIndex (P++A) (P++C) i↔i<k+1 := by
    simpa [raw,A,C,OffShortRawParts.leftWord,OffShortRawParts.rightWord,List.append_assoc,hP] using hCut
  have hE : degreeGateWordEnd e.val P=f.val :=
    off_native_decorated_raw_end hw _ e f (off_native_trunk_chain_reverse hw D f e hChain)
  have hFull := (off_short_fresh_actual_graft_exact_one_iff hw hSort e f D hChain A C
    (by simp [A]) (by simp [C]) hAW (by
      change U.card+1=2+A.length+(C.length-1)
      rw [hOne]
      simp only [A,C,List.length_cons,hWlen,hVlen]
      omega) hp).mpr hClean
  have hFull' : (offNativePairFootprint e.val (P++A) (P++C)).card+1=3+k+a+b := by
    refine hFull.trans ?_
    simp only [List.length_append,List.length_map,List.length_reverse,hLen,A,C,List.length_cons,hWlen,hVlen]
    omega
  have hBit' : decide (((P++A)[k]?).map Prod.snd=((P++C)[k]?).map Prod.snd)=shared := by
    have h := off_short_old_actual_raw_exit_bit raw k hP
    simpa [raw,A,C,OffShortRawParts.leftWord,OffShortRawParts.rightWord,List.append_assoc,hBit] using h
  have hSub := off_short_actual_complete_fresh_row_subset N d k a b L B G base shared e.val
    (P++A) (P++C) x y (Finset.mem_filter.mpr ⟨he,List.mem_toFinset.mp e.property⟩)
    (by simp [hP,A,hWlen]; omega) (by simp [hP,C,hVlen]; omega)
    (fun hh=>hNe (List.append_cancel_left hh)) hCut' hPA hPC
    (by rw [degree_gate_word_end_append,hE,hE₁]) (by rw [degree_gate_word_end_append,hE,hE₂])
    hFull' hB hA hC hJ hd hBit'
  obtain ⟨z,hz⟩ := hNon
  have hz' := hSub hz
  obtain ⟨τ,_,rfl⟩ := Finset.mem_map.mp hz
  exact Finset.mem_image.mpr ⟨(e.val,(P++A,P++C),τ),Finset.mem_filter.mpr ⟨hz',rfl⟩,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
