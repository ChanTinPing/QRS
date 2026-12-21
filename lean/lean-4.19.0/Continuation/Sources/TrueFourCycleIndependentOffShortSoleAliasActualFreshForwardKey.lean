module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRowNonempty
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Forward direction of the actual fresh positive-pair fibre:
read the same local unmarked port and a clean real backwards word
from each selected original pair. -/
theorem off_short_fresh_actual_forward_key
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hd : offShortReleaseCutoff L N<d)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualFreshSelected N d k a b L B G base shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    ∃ (e f : CutEdge G) (W V : DegreeGateWord) (D : List (OffNativeTrunkStep G T)),
      e.val=z.1 ∧
      (f.val,(W,V))∈offShortFreshActualUnmarkedPorts N d L a b G base shared ∧
      D.length=k ∧ offNativeTrunkChain hw f D e ∧
      (∀ j,¬offFreshActualBadLabelAt (f,offNativePairFootprint f.val W V)
        (D.map OffNativeTrunkStep.move) j) ∧
      let P := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
      z.2.1.1=P++W ∧ z.2.1.2=P++V := by
  intro T hw
  obtain ⟨_,_,hCanon,hEnd,hWL,hVL,hNe,_,hFull,_,ha,hb,hJ,_,he⟩ :=
    off_short_actual_fresh_selected_positive_exact N d k a b L B G base shared z hz
  let e : CutEdge G := ⟨z.1,List.mem_toFinset.mpr (Finset.mem_filter.mp he).2⟩
  obtain ⟨P,hLen,hLeft,hRight,hPrefix,hFlag,t,u,ht,hu,_,_,_,_,_,hT,hU,hCut,hDef,_⟩ :=
    off_short_actual_return_selected_local_arms N d k a b L B G base shared hSort z (Or.inr hz)
  let W := (P.terminal,P.leftStart)::P.left
  let V := (P.terminal,P.rightStart)::P.right
  let f₀ := degreeGateWordEnd z.1 P.earlier
  let j := d-P.earlier.length
  let F := degreeGateLayers T (degreeGateCoverStart f₀.1 f₀.2 base) j
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start f₀.1 f₀.2 base) j
  obtain ⟨D,f,hD,hRaw,hf⟩ := off_native_actual_forward_decorate G T hw P.earlier e none hPrefix
  let D' := D.reverse.map OffNativeTrunkStep.flip
  have hD' : offNativeTrunkChain hw f D' e := off_native_trunk_chain_reverse hw D e f hD
  have hRead : (D'.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw=P.earlier := by
    simpa [D',List.map_reverse,List.map_map,Function.comp_def,OffNativeTrunkStep.flip] using hRaw
  have hL' : z.2.1.1=P.earlier++W := by
    simpa [W,OffShortRawParts.leftWord,List.append_assoc] using hLeft.symm
  have hR' : z.2.1.2=P.earlier++V := by
    simpa [V,OffShortRawParts.rightWord,List.append_assoc] using hRight.symm
  have hWlen : W.length=1+a := by
    have hh := (congrArg List.length hL').symm.trans hWL
    simp only [List.length_append,hLen] at hh
    omega
  have hVlen : V.length=1+b := by
    have hh := (congrArg List.length hR').symm.trans hVL
    simp only [List.length_append,hLen] at hh
    omega
  change f.val=degreeGateWordEnd z.1 P.earlier at hf
  have hf₀ : canonicalEdge f₀.1 f₀.2=f.val := by
    unfold f₀
    rw [←hf]
    exact Prod.ext (min_eq_left (hSort f)) (max_eq_right (hSort f))
  have hValidW := (degree_gate_physical_ball_offers f₀.1 f₀.2 base T j W z.2.2).mp ⟨t,ht,hT⟩
  have hValidV := (degree_gate_physical_ball_offers f₀.1 f₀.2 base T j V z.2.2).mp ⟨u,hu,hU⟩
  rw [hf₀] at hValidW hValidV
  have hTyped : degreeGateTyped F T :=
    degree_gate_layers_typed (degreeGateCoverStart f₀.1 f₀.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) j
  have hRoot : degreeGatePaintEdge F.φ (0,1)=f.val := by
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart f₀.1 f₀.2 base) T (Nat.zero_le j)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart f₀.1 f₀.2 base) T (Nat.zero_le j)).φ_eq 1 (by change 1<2; decide)
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact hf₀
  have hPaint := off_short_native_pair_painted_footprint F hs T hTyped t u ht hu
  dsimp only at hPaint
  have hTW : degreeGateResourceAddress F hs (degreeGateBirthParent t) (F.live t ht).1=W := congrArg Prod.fst hT
  have hUV : degreeGateResourceAddress F hs (degreeGateBirthParent u) (F.live u hu).1=V := congrArg Prod.fst hU
  rw [hTW,hUV,hRoot] at hPaint
  change (offShortFormalPairSupport F hs t u ht hu).image F.φ=offNativePairFootprint f.val W V at hPaint
  have hSize := off_native_pair_formal_vertices_card F hs
    (degree_gate_unique_top_layers T _ _ base j) T hTyped (degreeGateBirthParent t)
    (degreeGateBirthParent u) (F.live t ht).1 (F.live u hu).1 1
  dsimp only at hSize
  rw [hTW,hUV] at hSize
  have hS := hSize hCut
  rw [hWlen,hVlen] at hS
  change (offShortFormalPairSupport F hs t u ht hu).card-((offShortFormalPairSupport F hs t u ht hu).image F.φ).card=1 at hDef
  rw [hPaint] at hDef
  change (offShortFormalPairSupport F hs t u ht hu).card=_ at hS
  have hCard : ((offShortFormalPairSupport F hs t u ht hu).image F.φ).card≤
      (offShortFormalPairSupport F hs t u ht hu).card := Finset.card_image_le
  rw [hPaint] at hCard
  have hLocalOne : (offNativePairFootprint f.val W V).card+1=3+a+b := by omega
  let y := degreeGateWordEnd z.1 z.2.1.1
  have hY₁ : degreeGateWordEnd f.val W=canonicalEdge y.1 y.2 := by
    unfold y
    rw [hCanon,hf,←degree_gate_word_end_append,←hL']
  have hY₂ : degreeGateWordEnd f.val V=canonicalEdge y.1 y.2 := by
    unfold y
    rw [hCanon,hf,←degree_gate_word_end_append,←hR']
    exact hEnd
  have hRow := off_short_actual_fresh_selected_mem_complete_row N d k a b L B G base shared z hz
  obtain ⟨τ,hτ,hzτ⟩ := Finset.mem_map.mp hRow
  have hType : τ=z.2.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hzτ
  have hτLive : z.2.2∈offFreshIncidentOffers T y.1 y.2 := hType ▸ (Finset.mem_filter.mp hτ).1
  have hτOut : degreeGateThird (canonicalEdge y.1 y.2) z.2.2∉
      offNativePairFootprint z.1 z.2.1.1 z.2.1.2 := hType ▸ (Finset.mem_filter.mp hτ).2
  have hSub : offNativePairFootprint f.val W V⊆offNativePairFootprint z.1 z.2.1.1 z.2.1.2 := by
    rw [hL',hR',off_short_raw_pair_footprint_graft T z.1 P.earlier W V hPrefix (by simp [W])
      (hf ▸ hValidW.1),←hf]
    exact Finset.subset_union_left
  have hPort : (f.val,(W,V))∈offShortFreshActualUnmarkedPorts N d L a b G base shared :=
    off_short_fresh_actual_local_unmarked_mem N d L a b G base shared f W V y.1 y.2 z.2.2
      (List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp f.property)))
      hValidW.1 hValidV.1 hWlen hVlen (fun h=>hNe (by rw [hL',hR',h]))
      (by simpa [W,V] using hCut) hY₁ hY₂ hLocalOne ha hb (by omega) hd
      (by simpa [W,V] using hFlag) hτLive (fun h=>hτOut (hSub h))
  have hGraft := off_short_fresh_actual_graft_exact_one_iff hw hSort e f D' hD' W V
    (by simp [W]) (by simp [V]) hValidW.1 (by rw [hWlen,hVlen]; omega)
  have hClean : ∀ j,¬offFreshActualBadLabelAt (f,offNativePairFootprint f.val W V)
      (D'.map OffNativeTrunkStep.move) j := by
    apply (hGraft ?_).mp
    · rw [hRead,←hL',←hR',hWL,hVL,hLen]
      rw [show e.val=z.1 from rfl,hFull]
      omega
    · rw [hRead]; exact hPrefix
  have hDlen : D'.length=k := by
    have hn := congrArg List.length hRaw
    simpa [D',hLen] using hn
  exact ⟨e,f,W,V,D',rfl,hPort,hDlen,hD',hClean,by rw [hRead]; exact ⟨hL',hR'⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
