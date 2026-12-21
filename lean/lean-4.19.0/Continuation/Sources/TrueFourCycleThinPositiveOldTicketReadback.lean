module

public import TrueFourCycleThinPositiveOldTicketCarrier
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Every literal old marked occurrence on a positive common chart
reads into the independent counted physical envelope. The witness
retains the exact native parent and nesting checks in its old row. -/
theorem off_thin_native_old_reads_ticket
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (he : e.1≠e.2)
    (hLong : 0<a+b) (hCut : k+1+a+b≤J)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinPositiveOldCell N d G base (k,a,b)) (hRoot : z.1=e) :
    ∃ q : OffThinPositiveOldEnvelopes N G e k a b hSort,
      OffThinPositiveOldTicketRepresents q z := by
  obtain ⟨hZ,hTag⟩ := (off_thin_positive_old_cell_mem N d G base (k,a,b) z).mp hz
  have hClip : k+1+a+b≤offShortReleaseCutoff J N := by unfold offShortReleaseCutoff; omega
  obtain ⟨sFlag,hOldSelected⟩ :=
    (off_thin_positive_old_cell_source_selector N d k a b J G base hClip (by omega) (by omega) z).mp hz
  have hRead := off_thin_positive_native_selector_read_tape N d k a b J 0 G base sFlag
    (fun f=>(hSort f.val f.property).le) z hLong (Or.inl hOldSelected)
  rw [hRoot] at hRead
  obtain ⟨D,x,s,t,y,L,V,I,hD,hLeft,hRight,hL,hV,hTraceL,hTraceR,
    hYL,hYR,hPL,hPR,hJoin,hIL,hB,hChain,hRep,hBan⟩ := hRead

  have hLeftStart : D.leftStart=edge x s := by
    rw [degree_gate_word_end_append] at hPL
    exact hPL
  have hRightStart : D.rightStart=edge x t := by
    rw [degree_gate_word_end_append] at hPR
    exact hPR
  simp only [hLeftStart,hRightStart] at hB hBan
  let P := D.earlier++[(D.terminal,edge x s)]
  let Q := D.earlier++[(D.terminal,edge x t)]
  have hWordL : P++D.left=z.2.1.1 := by simpa only [P,hLeftStart] using hLeft
  have hWordR : Q++D.right=z.2.1.2 := by simpa only [Q,hRightStart] using hRight
  let B := offNativePairFootprint e P Q
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨_,_,_,hShared,hW,hW',hFull⟩ := off_thin_native_single_alias_raw_fields N d
    (k+1+a) (k+1+b) (k+1) 0 G base z hZ (Or.inl hTag)
  have hAllowedL : degreeGateAllowedWord T e none (P++D.left) := by
    rw [←hRoot,hWordL]
    exact hW
  have hAllowedR : degreeGateAllowedWord T e none (Q++D.right) := by
    rw [←hRoot,hWordR]
    exact hW'
  have hP := ((degree_gate_allowed_word_append T e none P D.left).mp hAllowedL).1
  have hQ := ((degree_gate_allowed_word_append T e none Q D.right).mp hAllowedR).1
  obtain ⟨hC,hPort⟩ := (off_thin_native_common_port_iff T e he D.earlier D.terminal k x s t).mpr
    ⟨hD,hP,hQ,hB⟩
  let c : OffThinActualTrunk N G e k := ⟨(D.earlier,D.terminal),hC⟩
  let p : ↥(offThinTrunkPorts N G e k c) := ⟨(x,s,t),hPort⟩
  have hBF : B=offThinActualTrunkBan c := off_thin_snoc_prefix_footprint e _ _ _ _
  let A := offThinTrunkPhysicalPort N G e k hSort c p
  let R := I++[t]
  have hLen : R.length=a+b := by simp [R,hIL]
  have hMasks : R∈offThinTrunkPortRims N G e k (a+b) hSort c p := by
    change R∈offThinPhysicalRimListRoster G A.x hSort (a+b) A.s A.t (offThinActualTrunkBan c)
    apply (off_thin_physical_rim_list_mem_iff G A.x hSort (a+b) hLong A.s A.t _ R hLen).mpr
    obtain ⟨hx,hs,ht⟩ := off_thin_trunk_physical_port_labels N G e k hSort c p
    change A.x.val=x at hx
    change offThinSpokeLabel G A.x hSort A.s=s at hs
    change offThinSpokeLabel G A.x hSort A.t=t at ht
    have hUL : s::R=(s::I)++[t] := rfl
    have hLast : R.getLast?.getD s=t := by simp [R,List.getLast?_append]
    simp only [hx,hs,ht,←hBF,hUL,hLast,hLen]
    exact ⟨hChain,True.intro,by simpa only [hIL] using hRep,by simpa only [hIL] using hBan⟩
  let tape : ↥(offThinTrunkPortRims N G e k (a+b) hSort c p) := ⟨R,hMasks⟩
  have hCursor : (s::R)[a]?=some y := by
    change ((s::I)++[t])[a]?=some y
    rw [←hJoin,←hL]
    exact off_thin_joined_rim_centre s t y L V hYR
  have hPL' : degreeGateWordEnd e P=edge x s := by
    unfold P
    rw [degree_gate_word_end_append]; rfl
  have hPR' : degreeGateWordEnd e Q=edge x t := by
    unfold Q
    rw [degree_gate_word_end_append]; rfl
  have hSL : ({x,s}:Finset ℕ)⊆B := by
    have H := off_thin_allowed_end_subset_footprint T e P none hP
    rw [hPL'] at H
    have hSet : ({(edge x s).1,(edge x s).2}:Finset ℕ)={x,s} := by
      rcases le_total x s with hv|hv
      · rw [edge_of_le hv]
      · rw [edge_comm,edge_of_le hv,Finset.pair_comm]
    rw [hSet] at H
    exact H.trans Finset.subset_union_left
  have hSR : ({x,t}:Finset ℕ)⊆B := by
    have H := off_thin_allowed_end_subset_footprint T e Q none hQ
    rw [hPR'] at H
    have hSet : ({(edge x t).1,(edge x t).2}:Finset ℕ)={x,t} := by
      rcases le_total x t with hv|hv
      · rw [edge_of_le hv]
      · rw [edge_comm,edge_of_le hv,Finset.pair_comm]
    rw [hSet] at H
    intro v hv
    have h := H hv
    simp only [B,offNativePairFootprint,Finset.mem_union] at h ⊢
    exact h.elim (fun h=>Or.inl (Or.inl h)) Or.inr
  have hPaint := off_thin_joined_ban_eq e P Q D.left D.right x s t y L V I hTraceL hTraceR hYL hYR
    (by omega) hJoin.symm hSL hSR
  have hEnd : degreeGateWordEnd z.1 z.2.1.1=edge x y := by
    rw [hRoot,←hWordL,degree_gate_word_end_append,hPL',
      off_thin_rim_word_end x s L D.left hTraceL,hYL,Option.getD_some]
  have hNativeTip := off_thin_old_selected_mem_complete_row N d _ _ _ _ G base z hZ hTag
  change z∈offThinActualCompleteOldTipRow T z.1 z.2.1.1 z.2.1.2
    (degreeGateWordEnd z.1 z.2.1.1).1 (degreeGateWordEnd z.1 z.2.1.1).2 at hNativeTip
  rw [hEnd,hRoot,←hWordL,←hWordR] at hNativeTip
  obtain ⟨τ,hτ,hObj⟩ := Finset.mem_map.mp hNativeTip
  have hType : τ=z.2.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hObj
  have hTip : z.2.2∈offThinActualOldTipOffers T e (P++D.left) (Q++D.right)
      (edge x y).1 (edge x y).2 := hType ▸ hτ
  have hIn : z.2.2∈offThinTrunkRimEnrolledTips c x s a R := by
    obtain ⟨hLive,hOld,_,_,_⟩ := Finset.mem_filter.mp hTip
    unfold offThinTrunkRimEnrolledTips
    rw [hCursor,Option.getD_some,←hBF]
    apply Finset.mem_filter.mpr
    exact ⟨hLive,by simpa only [R,List.dropLast_concat,hPaint] using hOld⟩
  have hn : (P++D.left)≠(Q++D.right) := by
    intro h
    obtain ⟨f,_,hE⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨m,n⟩,hMN,hZ'⟩ := Finset.mem_image.mp hE
    obtain ⟨_,hNe,hSame,_,_,_⟩ := Finset.mem_filter.mp hMN
    have hML : m.1=z.2.1.1 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hZ'
    have hNR : n.1=z.2.1.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hZ'
    exact hNe (Prod.ext (hML.trans (hWordL.symm.trans (h.trans (hWordR.trans hNR.symm)))) hSame)
  have hCut' (i : ℕ) : DegreeGateSharedIndex (P++D.left) (Q++D.right) i↔i<k+1 := by
    rw [hWordL,hWordR]
    exact hShared i
  have hPaintCount : (offNativePairFootprint e (P++D.left) (Q++D.right)).card+1=2+(k+1+a)+b := by
    rw [←hRoot,hWordL,hWordR]
    simpa only [Nat.add_sub_cancel_left] using hFull
  refine ⟨⟨c,p,tape,⟨z.2.2,hIn⟩⟩,L,V,y,D.left,D.right,hL,hV,hYL,hYR,
    hJoin.symm,hTraceL,hTraceR,hAllowedL,hAllowedR,hn,hCut',hPaintCount,hTip,?_⟩
  exact Prod.ext hRoot (Prod.ext (Prod.ext hWordL.symm hWordR.symm) rfl)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
