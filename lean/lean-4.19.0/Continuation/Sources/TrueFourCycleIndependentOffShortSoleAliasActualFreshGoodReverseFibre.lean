module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshForwardKey
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Reverse direction of the actual fresh positive-pair fibre.
Take a real relaxed incidence path, keep its clean labels, and
graft its own ordered local port. The good host supplies at least
one true fresh name, to certify membership in the image selector. -/
theorem off_short_actual_fresh_reverse_good_key (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ G,offShortReleaseGood N i G→
    ∀ (d B a b k : ℕ) (base : Offer) (shared : Bool) (e f : CutEdge G)
      (W V : DegreeGateWord),
      k+1+a+b≤offShortReleaseCutoff L N → offShortReleaseCutoff L N<d → B≤k →
      (f.val,(W,V))∈offShortFreshActualPortsAtPivot N d L a b G base shared f →
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      let S : OffFreshBackwardState G := (f,offNativePairFootprint f.val W V)
      ∀ R∈offShortTrueBackToRoot hw e k S,
      (∀ j,¬offFreshActualBadLabelAt S R j) →
      let P := offShortOldForwardFromBack f R
      (P++W,P++V)∈offShortFreshActualFixedRootKeys N d k a b L B G base shared e := by
  filter_upwards [off_short_actual_fresh_full_row_nonempty L] with N hNames
  intro i hi G hg d B a b k base shared e f W V hJ hd hB hPort T hw S R hR hClean P
  have hSort (e : CutEdge G) : e.val.1≤e.val.2 :=
    (physicalCompleteGraph_labels N (hg.2.2.subset (List.mem_toFinset.mp e.property))).1.le
  obtain ⟨z,hz,hCast⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hPort).1
  have hRoot : z.1=f.val := congrArg Prod.fst hCast
  have hWL : z.2.1.1=W := congrArg (fun z : Edge×(DegreeGateWord×DegreeGateWord)=>z.2.1) hCast
  have hVR : z.2.1.2=V := congrArg (fun z : Edge×(DegreeGateWord×DegreeGateWord)=>z.2.2) hCast
  obtain ⟨hAW,hCV,hCanon,hEqual,hLenL,hLenR,hDiff,hCut,hOne,_,ha,hb,_,hMode,_⟩ :=
    off_short_actual_fresh_selected_positive_exact N d 0 a b L 0 G base shared z hz
  obtain ⟨R₀,hZero,hV₁,hV₂⟩ :=
    off_short_native_raw_parts_exist z.2.1.1 z.2.1.2 0 ((hCut 0).mpr (by decide))
  have hNil : R₀.earlier=[] := List.length_eq_zero_iff.mp hZero
  have hW : W=(R₀.terminal,R₀.leftStart)::R₀.left := by
    rw [←hWL,←hV₁]
    simp [OffShortRawParts.leftWord,hNil]
  have hV : V=(R₀.terminal,R₀.rightStart)::R₀.right := by
    rw [←hVR,←hV₂]
    simp [OffShortRawParts.rightWord,hNil]
  simp only [hRoot,hWL,hVR,hW,hV] at hAW hCV hLenL hLenR hDiff hCut hOne hMode
  have hla : R₀.left.length=a := by simp at hLenL; omega
  have hlb : R₀.right.length=b := by simp at hLenR; omega
  have hMode' : decide (R₀.leftStart=R₀.rightStart)=shared := by simpa using hMode
  have hBreak : ¬DegreeGateSharedIndex ((R₀.terminal,R₀.leftStart)::R₀.left)
      ((R₀.terminal,R₀.rightStart)::R₀.right) 1 := fun h=>by have := (hCut 1).mp h; omega
  obtain ⟨D,hMap,_⟩ := off_short_true_back_to_root_decorates_uniquely hw e S k R hR
  have hChain : offNativeTrunkChain hw f D.val e := D.property.2
  have hClean' : ∀ j,¬offFreshActualBadLabelAt S (D.val.map OffNativeTrunkStep.move) j := by rw [hMap]; exact hClean
  have hP : P=(D.val.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw := by
    unfold P
    rw [←hMap]
    exact off_short_old_back_recovers_forward hw D.val f e hChain
  have hCore : (offNativePairFootprint f.val W V).card+1=3+a+b := by rw [hW,hV]; simpa using hOne
  obtain ⟨hp,_,_⟩ := off_short_fresh_clean_actual_graft_is_allowed hw hSort e f D.val hChain
    R₀.terminal R₀.leftStart R₀.rightStart R₀.left R₀.right hAW hCV
    (by rw [←hW,←hV]; exact hClean')
  have hPP : degreeGateAllowedWord T e.val none P := by rw [hP]; exact hp
  have hOne' := (off_short_fresh_actual_graft_exact_one_iff hw hSort e f D.val hChain W V
    (by rw [hW]; simp) (by rw [hV]; simp) (hW.symm ▸ hAW)
    (by rw [hCore]; simp only [hW,hV,List.length_cons,hla,hlb]; omega) hp).mpr hClean'
  rw [←hP] at hOne'
  have hPCap : (offNativePairFootprint e.val (P++W) (P++V)).card≤offShortReleaseOldCap L N := by
    have hPL : P.length=k := by rw [hP]; simpa using D.property.1
    simp only [List.length_append,hW,hV,List.length_cons,hla,hlb,hPL] at hOne'
    rw [hW,hV]
    unfold offShortReleaseOldCap
    omega
  let y := degreeGateWordEnd z.1 z.2.1.1
  have hYW : degreeGateWordEnd f.val W=canonicalEdge y.1 y.2 := by
    unfold y
    rw [hCanon,←hRoot,←hWL]
  have hYV : degreeGateWordEnd f.val V=canonicalEdge y.1 y.2 := by
    unfold y
    rw [hCanon,←hRoot,←hVR]
    exact hEqual
  change canonicalEdge y.1 y.2=y at hCanon
  have hLiveY : y∈G.toFinset := by
    have hRow := off_short_actual_fresh_selected_mem_complete_row N d 0 a b L 0 G base shared z hz
    obtain ⟨τ,hτ,_⟩ := Finset.mem_map.mp hRow
    obtain ⟨hτ,_⟩ := Finset.mem_filter.mp hτ
    obtain ⟨hT,hI⟩ := Finset.mem_filter.mp hτ
    apply List.mem_toFinset.mpr
    exact eligible_iff_edges.mp ((Finset.mem_filter.mp hT).2) y (hCanon ▸ hI)
  obtain ⟨τ,hτ⟩ := hNames i hi G hg ⟨y,hLiveY⟩
    (offNativePairFootprint e.val (P++W) (P++V)) hPCap
  have hNon : (offShortActualCompleteFreshTipRow T e.val (P++W) (P++V) y.1 y.2).Nonempty := by
    refine ⟨(e.val,(P++W,P++V),τ),Finset.mem_map.mpr ⟨τ,?_ ,rfl⟩⟩
    simpa only [hCanon] using hτ
  rw [hP,hW,hV]
  refine off_short_fresh_actual_reverse_key_mem N d L B a b k G base shared e f D.val R₀.terminal
    R₀.leftStart R₀.rightStart R₀.left R₀.right hSort
    (List.mem_toFinset.mpr (hg.2.2.subset (List.mem_toFinset.mp e.property))) D.property.1
    hla hlb hBreak hDiff hB ha hb hJ hd hMode' hChain hAW hCV ?_ ?_ y.1 y.2 ?_ ?_ ?_
  · simpa [hW,hV] using hCore
  · simpa only [←hW,←hV] using hClean'
  · simpa only [←hW] using hYW
  · simpa only [←hV] using hYV
  · simpa only [←hP,←hW,←hV] using hNon

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
