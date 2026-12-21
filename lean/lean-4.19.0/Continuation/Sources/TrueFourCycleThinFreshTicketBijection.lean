module

public import TrueFourCycleThinActualTicketPrices
public import TrueFourCycleThinNativeTapeAdmission
public import TrueFourCycleThinLiteralFreshFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def OffThinPositiveFreshTicketEncodes
    {N : ℕ} {G : Graph} {e : Edge} {k a b : ℕ} {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (q : OffThinPositiveFreshTickets N G e k a b hSort) (z : DegreeGateHostMarkedObject) : Prop :=
  let c := q.1.val
  let x := q.2.1.val.1
  let s := q.2.1.val.2.1
  let t := q.2.1.val.2.2
  let R := q.2.2.1.val
  let τ := q.2.2.2.val
  let PL := c.1++[(c.2,edge x s)]
  let PR := c.1++[(c.2,edge x t)]
  ∃ (L V : List ℕ) (y : ℕ) (W W' : DegreeGateWord),
    L.length=a ∧ V.length=b ∧
    (s::L).getLast?=some y ∧ (t::V).getLast?=some y ∧
    (s::R)=(s::L).dropLast++(t::V).reverse ∧
    OffShortAliasRimTrace x s L W ∧ OffShortAliasRimTrace x t V W' ∧
    z=(e,(PL++W,PR++W'),τ)

theorem off_thin_joined_rim_centre
    (s t y : ℕ) (L V : List ℕ) (h : (t::V).getLast?=some y) :
    ((s::L).dropLast++(t::V).reverse)[L.length]?=some y := by
  have hLen : (s::L).dropLast.length=L.length := by simp
  rw [List.getElem?_append_right (by omega),hLen,Nat.sub_self]
  rwa [←List.head?_eq_getElem?,List.head?_reverse]

theorem off_thin_rim_word_end (x s : ℕ) (L : List ℕ) (W : DegreeGateWord)
    (h : OffShortAliasRimTrace x s L W) :
    degreeGateWordEnd (edge x s) W=edge x ((s::L).getLast?.getD s) := by
  induction L generalizing s W with
  | nil =>
    cases W with
    | nil => rfl
    | cons z W => simp [OffShortAliasRimTrace] at h
  | cons y L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at h
    | cons z W =>
      rcases z with ⟨τ,f⟩
      obtain ⟨_,rfl,_,hR⟩ := h
      change degreeGateWordEnd (edge x s) ([(τ,edge x y)]++W)=_
      rw [degree_gate_word_end_append]
      change degreeGateWordEnd (edge x y) W=_
      rw [ih y W hR]
      cases L <;> simp [List.getLast?]

theorem off_thin_joined_ban_eq
    (e : Edge) (P Q W W' : DegreeGateWord) (x s t y : ℕ) (L V I : List ℕ)
    (hL : OffShortAliasRimTrace x s L W) (hR : OffShortAliasRimTrace x t V W')
    (hYL : (s::L).getLast?=some y) (hYR : (t::V).getLast?=some y)
    (hSize : 0<L.length+V.length)
    (hJoin : (s::I)++[t]=(s::L).dropLast++(t::V).reverse) :
    let B := offNativePairFootprint e P Q
    ({x,s}:Finset ℕ)⊆B → ({x,t}:Finset ℕ)⊆B →
    offNativePairFootprint e (P++W) (Q++W')=B∪I.toFinset := by
  intro B hSL hSR
  have hs : s∈B := hSL (by simp)
  have ht : t∈B := hSR (by simp)
  obtain ⟨I',_,hEq,hSet⟩ := off_thin_joined_interior_footprint B s t y L V hs ht hYL hYR hSize
  have hI : I=I' := List.append_cancel_right (List.cons.inj
    (show s::(I++[t])=s::(I'++[t]) from hJoin.trans hEq)).2
  have H := off_thin_grafted_pair_face_footprint e P Q W W' x s t L V hL hR hSL hSR
  change offNativePairFootprint e (P++W) (Q++W')=B∪L.toFinset∪V.toFinset at H
  exact H.trans (by rw [hI]; exact hSet)

theorem off_thin_fresh_ticket_encodes_native
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hG : G.Sublist (physicalCompleteGraph N)) (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hLong : 3≤a+b) (hCut : k+1+a+b≤J) (hDepth : J<d)
    (v : OffThinPositiveFreshTickets N G e k a b hSort) :
    ∃ z∈offThinPositiveFreshRootRoster N d J G base e (k,a,b),
      OffThinPositiveFreshTicketEncodes v z := by
  rcases v with ⟨c,p,R,τ⟩
  let x := p.val.1
  let s := p.val.2.1
  let t := p.val.2.2
  let P := c.val.1++[(c.val.2,edge x s)]
  let Q := c.val.1++[(c.val.2,edge x t)]
  let B := offNativePairFootprint e P Q
  let I := R.val.dropLast
  have hf : e.1<e.2 := hSort e (List.mem_toFinset.mpr (Finset.mem_filter.mp he).2)
  obtain ⟨hK,hPair,hP,hQ,hPL,hPR,hST,hp,hq,hCard,hSL,hSR,hpIn,hqIn⟩ :=
    off_thin_counted_common_port_admission _ e hf.ne c.val.1 c.val.2 k x s t c.property p.property
  change c.val.1.length=k at hK
  have hPlen : P.length=k+1 := by simp [P,hK]
  have hQlen : Q.length=k+1 := by simp [Q,hK]
  obtain ⟨hLen,hChain,hEnd,hRep,hBan⟩ := off_thin_trunk_rim_labels hSort (by omega) c p R
  have hT : R.val.getLast?=some t := by
    cases hLast : R.val.getLast? with
    | none => have H := List.getLast?_eq_none_iff.mp hLast; simp [H] at hLen; omega
    | some r => simpa [hLast,t] using hEnd
  have hSplit : I++[t]=R.val :=
    List.dropLast_append_getLast? t (by rw [hT]; simp)
  have hIL : I.length+1=a+b := by
    have H := congrArg List.length hSplit
    simpa [hLen] using H
  have hBEq : B=offThinActualTrunkBan c := off_thin_snoc_prefix_footprint e _ _ _ _
  have hU : (s::I)++[t]=s::R.val := by
    change s::(I++[t])=s::R.val
    rw [hSplit]
  have hNeeds := off_thin_masked_list_native_fresh_fibre N d J G hG base e he P Q x s t
    (some (degreeGateThird (edge x s) c.val.2)) (some (degreeGateThird (edge x t) c.val.2))
    I a b hIL hLong (by omega) hDepth hPair hP hQ hPL hPR hST hp hq
  have hMasks :
      ((s::I)++[t]).Chain' (OffThinPhysicalLink G x) ∧
      (∀ (i j : ℕ) (hi : i<((s::I)++[t]).length) (hj : j<((s::I)++[t]).length), i<j →
        ¬(i=0 ∧ j=I.length+1) → ((s::I)++[t])[i]≠((s::I)++[t])[j]) ∧
      (∀ (j : ℕ) (hj : j<((s::I)++[t]).length), 0<j → j<I.length+1 → ((s::I)++[t])[j]∉B) := by
    have hIdx : I.length+1=R.val.length := hIL.trans hLen.symm
    rw [hU,hBEq,hIdx]
    exact ⟨hChain,hRep,hBan⟩
  obtain ⟨L,V,y,W,W',hL,hV,hYL,hYR,hJoin,hTraceL,hTraceR,hFibre⟩ := hNeeds
    (by change B.card=2+P.length; change B.card=3+k at hCard; omega) hSL hSR (by simpa using hpIn) (by simpa using hqIn) hMasks.1 hMasks.2.1 hMasks.2.2
  have hY : (s::R.val)[a]?=some y := by
    rw [←hU,hJoin,←hL]
    exact off_thin_joined_rim_centre s t y L V hYR
  have hF := off_thin_joined_ban_eq e P Q W W' x s t y L V I hTraceL hTraceR hYL hYR
    (by omega) hJoin hSL hSR
  have hRow : (e,(P++W,Q++W'),τ.val)∈offShortActualCompleteFreshTipRow
      (liveProposals (physicalCompleteOffers N) G) e (P++W) (Q++W')
      (edge x y).1 (edge x y).2 := by
    apply Finset.mem_map.mpr
    refine ⟨τ.val,?_ ,rfl⟩
    have H := τ.property
    let o : Offer := τ.val
    change o∈offThinTrunkRimFreshTips c x s a R.val at H
    unfold offThinTrunkRimFreshTips at H
    rw [hY] at H
    simpa only [Option.getD_some,hF,←hBEq,I,B] using H
  have hMember : (e,(P++W,Q++W'),τ.val)∈offThinNativeFreshWordFibre N d
      (k+1+a) (k+1+b) (k+1) (J+1) G base e (P++W) (Q++W') := by
    rw [←hPlen,hFibre]
    exact hRow
  obtain ⟨u,hu,hObj⟩ := Finset.mem_map.mp hMember
  obtain ⟨hWords,hTag⟩ := (Finset.mem_filter.mp hu).2
  have hRoot : u.val.1=e := congrArg Prod.fst hObj
  refine ⟨(e,(P++W,Q++W'),τ.val),Finset.mem_map.mpr ⟨u,?_ ,hObj⟩,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hRoot,hTag⟩
  · exact ⟨L,V,y,W,W',hL,hV,hYL,hYR,hU.symm.trans hJoin,hTraceL,hTraceR,rfl⟩


theorem off_thin_native_fresh_reads_ticket
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (he : e.1≠e.2)
    (hLong : 0<a+b) (hCut : k+1+a+b≤J)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinPositiveFreshRootRoster N d J G base e (k,a,b)) :
    ∃ q : OffThinPositiveFreshTickets N G e k a b hSort,
      OffThinPositiveFreshTicketEncodes q z := by
  have hZ' : ∃ hZ : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G,
      offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1) (J+1) G base
        ⟨z,hZ⟩=.returnShort := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨u.property,(Finset.mem_filter.mp hu).2.2⟩
  obtain ⟨hZ,hTag⟩ := hZ'
  have hRoot := (off_thin_positive_fresh_root_to_actual_selector N d J k a b G base e hCut z hz).1
  obtain ⟨D,x,s,t,y,L,V,I,hD,hLeft,hRight,hL,hV,hTraceL,hTraceR,
    hYL,hYR,hPL,hPR,hJoin,hIL,hB,hChain,hRep,hBan⟩ :=
    off_thin_positive_fresh_root_readback N d J k a b G base e
      (fun f=>(hSort f.val f.property).le) hCut hLong z hz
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
  obtain ⟨_,_,_,_,hW,hW',_⟩ := off_thin_native_single_alias_raw_fields N d _ _ _ _ G base z hZ
    (Or.inr (Or.inl hTag))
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
  have hNativeTip := off_thin_native_fresh_selected_mem_complete_row N d _ _ _ _ G base z hZ hTag
  change z∈offShortActualCompleteFreshTipRow T z.1 z.2.1.1 z.2.1.2
    (degreeGateWordEnd z.1 z.2.1.1).1 (degreeGateWordEnd z.1 z.2.1.1).2 at hNativeTip
  rw [hEnd,hRoot,←hWordL,←hWordR] at hNativeTip
  obtain ⟨τ,hτ,hObj⟩ := Finset.mem_map.mp hNativeTip
  have hType : τ=z.2.2 := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hObj
  have hFresh : z.2.2∈offThinTrunkRimFreshTips c x s a R := by
    rw [←hType]
    unfold offThinTrunkRimFreshTips
    rw [hCursor,Option.getD_some,←hBF]
    simpa only [offShortActualCompleteFreshTipRow, R,List.dropLast_concat,hPaint] using hτ
  refine ⟨⟨c,p,tape,⟨z.2.2,hFresh⟩⟩,L,V,y,D.left,D.right,hL,hV,hYL,hYR,
    hJoin.symm,hTraceL,hTraceR,?_⟩
  exact Prod.ext hRoot (Prod.ext (Prod.ext hWordL.symm hWordR.symm) rfl)


private theorem off_thin_offer_labels_unique (τ σ : Offer) (h : faceVerts τ=faceVerts σ) :
    τ=σ := by
  have h₁ : τ.a∈faceVerts σ := h ▸ (by simp [faceVerts])
  have h₂ : τ.b∈faceVerts σ := h ▸ (by simp [faceVerts])
  have h₃ : τ.c∈faceVerts σ := h ▸ (by simp [faceVerts])
  have h₄ : σ.a∈faceVerts τ := h.symm ▸ (by simp [faceVerts])
  have h₅ : σ.b∈faceVerts τ := h.symm ▸ (by simp [faceVerts])
  have h₆ : σ.c∈faceVerts τ := h.symm ▸ (by simp [faceVerts])
  have ht₁ := τ.ab
  have ht₂ := τ.bc
  have hs₁ := σ.ab
  have hs₂ := σ.bc
  simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at h₁ h₂ h₃ h₄ h₅ h₆
  have ha : τ.a=σ.a := by omega
  have hb : τ.b=σ.b := by omega
  have hc : τ.c=σ.c := by omega
  cases τ
  cases σ
  simp_all

theorem off_thin_words_unique_from_rim (x s : ℕ) (L : List ℕ) (W V : DegreeGateWord)
    (hW : OffShortAliasRimTrace x s L W) (hV : OffShortAliasRimTrace x s L V) : W=V := by
  induction L generalizing s W V with
  | nil => cases W <;> cases V <;> simp_all [OffShortAliasRimTrace]
  | cons y L ih =>
    cases W with
    | nil => simp_all [OffShortAliasRimTrace]
    | cons f W =>
      cases V with
      | nil => simp [OffShortAliasRimTrace] at hV
      | cons g V =>
        rcases f with ⟨τ,f⟩
        rcases g with ⟨σ,g⟩
        obtain ⟨hτ,rfl,_,hWT⟩ := hW
        obtain ⟨hσ,rfl,_,hVT⟩ := hV
        rw [off_thin_offer_labels_unique τ σ (hτ.trans hσ.symm),ih y W V hWT hVT]

theorem off_thin_joined_arm_split_unique
    (s t y y' : ℕ) (L V L' V' : List ℕ)
    (hLen : L.length=L'.length)
    (hL : (s::L).getLast?=some y) (hL' : (s::L').getLast?=some y')
    (hR : (t::V).getLast?=some y) (hR' : (t::V').getLast?=some y')
    (hU : (s::L).dropLast++(t::V).reverse=(s::L').dropLast++(t::V').reverse) :
    L=L' ∧ V=V' := by
  have hY : y=y' := by
    have h := congrArg (fun R : List ℕ=>R[L.length]?) hU
    dsimp only at h
    rw [off_thin_joined_rim_centre s t y L V hR,hLen,
      off_thin_joined_rim_centre s t y' L' V' hR'] at h
    exact Option.some.inj h
  subst y'
  have hDropLen : (s::L).dropLast.length=(s::L').dropLast.length := by simp [hLen]
  obtain ⟨hDrop,hTail⟩ := List.append_inj hU hDropLen
  have hLeft : s::L=s::L' := by
    have hA := List.dropLast_append_getLast? y (show y∈(s::L).getLast? by rw [hL]; simp)
    have hB := List.dropLast_append_getLast? y (show y∈(s::L').getLast? by rw [hL']; simp)
    rw [←hA,←hB,hDrop]
  exact ⟨(List.cons.inj hLeft).2,(List.cons.inj (List.reverse_inj.mp hTail)).2⟩

private theorem off_thin_ticket_mark_unique
    {N : ℕ} {G : Graph} {e : Edge} {k a b : ℕ} {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (v : OffThinPositiveFreshTickets N G e k a b hSort) (z z' : DegreeGateHostMarkedObject)
    (h : OffThinPositiveFreshTicketEncodes v z) (h' : OffThinPositiveFreshTicketEncodes v z') :
    z=z' := by
  rcases v with ⟨c,p,R,τ⟩
  obtain ⟨L,V,y,W,W',hL,_,hYL,hYR,hJoin,hTraceL,hTraceR,rfl⟩ := h
  obtain ⟨L',V',y',U,U',hL',_,hYL',hYR',hJoin',hTraceL',hTraceR',hZ⟩ := h'
  obtain ⟨hLeft,hRight⟩ := off_thin_joined_arm_split_unique _ _ _ _ _ _ _ _
    (hL.trans hL'.symm) hYL hYL' hYR hYR' (hJoin.symm.trans hJoin')
  subst L'; subst V'
  have h₁ := off_thin_words_unique_from_rim _ _ _ W U hTraceL hTraceL'
  have h₂ := off_thin_words_unique_from_rim _ _ _ W' U' hTraceR hTraceR'
  simpa only [←h₁,←h₂] using hZ.symm

private theorem off_thin_mark_ticket_unique
    {N : ℕ} {G : Graph} {e : Edge} {k a b : ℕ} {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (hLong : 0<a+b) (v v' : OffThinPositiveFreshTickets N G e k a b hSort)
    (z : DegreeGateHostMarkedObject)
    (h : OffThinPositiveFreshTicketEncodes v z) (h' : OffThinPositiveFreshTicketEncodes v' z) :
    v=v' := by
  have hL₁ := (off_thin_clean_trunk_roster_spec _ v.1.val.1 k e {e.1,e.2} none v.1.val.2
    (by intro _ h; exact h) (by simp)).mp v.1.property |>.1
  have hL₂ := (off_thin_clean_trunk_roster_spec _ v'.1.val.1 k e {e.1,e.2} none v'.1.val.2
    (by intro _ h; exact h) (by simp)).mp v'.1.property |>.1
  rcases v with ⟨⟨⟨D,σ⟩,hTrunk⟩,⟨⟨x,s,t⟩,hPort⟩,⟨R,hR⟩,⟨τ,hτ⟩⟩
  rcases v' with ⟨⟨⟨D',σ'⟩,hTrunk'⟩,⟨⟨x',s',t'⟩,hPort'⟩,⟨R',hR'⟩,⟨τ',hτ'⟩⟩
  change D.length=k at hL₁
  change D'.length=k at hL₂
  let PL := D++[(σ,edge x s)]
  let PR := D++[(σ,edge x t)]
  let PL' := D'++[(σ',edge x' s')]
  let PR' := D'++[(σ',edge x' t')]
  obtain ⟨L,V,y,W,W',hL,hV,hYL,hYR,hJoin,hTraceL,hTraceR,hMark⟩ := h
  obtain ⟨L',V',y',U,U',hL',hV',hYL',hYR',hJoin',hTraceL',hTraceR',hMark'⟩ := h'
  have hMarks : (e,(PL++W,PR++W'),τ)=(e,(PL'++U,PR'++U'),τ') := hMark.symm.trans hMark'
  have hWordL := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hMarks
  have hWordR := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hMarks
  have hTip := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hMarks
  have hEnd (D : DegreeGateWord) (σ : Offer) (f : Edge) :
      degreeGateWordEnd e (D++[(σ,f)])=f := by rw [degree_gate_word_end_append]; rfl
  obtain ⟨hP,hQ,hX,hS,hT,hLeft,hRight⟩ := off_thin_native_rim_key_unique e
    PL PR PL' PR' W W' U U' x x' s t s' t' L V L' V' (by simp [PL,PL',hL₁,hL₂])
    (by simp [PR,PR',hL₁,hL₂]) hWordL hWordR (hEnd _ _ _) (hEnd _ _ _)
    (hEnd _ _ _) (hEnd _ _ _) hTraceL hTraceR hTraceL' hTraceR' (by omega)
  subst x'; subst s'; subst t'; subst L'; subst V'
  have hRim : R=R' := (List.cons.inj (hJoin.trans hJoin'.symm)).2
  have ⟨hPrefix,hLast⟩ := off_thin_native_prefix_suffix_unique D D' [(σ,edge x s)]
    [(σ',edge x s)] (hL₁.trans hL₂.symm) hP
  have hSigma : σ=σ' := congrArg Prod.fst (List.cons.inj hLast).1
  change τ=τ' at hTip
  subst D'; subst σ'; subst R'; subst τ'
  rfl

/-- The literal positive long fresh native roster has exactly the
cardinality of the independent same-host trunk × six ports × masked
spectral rim × allowed tip carrier, with no multiplicity assumption. -/
def off_thin_positive_fresh_actual_ticket_equiv
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hG : G.Sublist (physicalCompleteGraph N)) (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hLong : 3≤a+b) (hCut : k+1+a+b≤J) (hDepth : J<d) :
    OffThinPositiveFreshTickets N G e k a b hSort ≃
      ↥(offThinPositiveFreshRootRoster N d J G base e (k,a,b)) := by
  let h (v : OffThinPositiveFreshTickets N G e k a b hSort) :=
    off_thin_fresh_ticket_encodes_native N d J k a b G base e hG hSort he hLong hCut hDepth v
  let f (v : OffThinPositiveFreshTickets N G e k a b hSort) :
      ↥(offThinPositiveFreshRootRoster N d J G base e (k,a,b)) :=
    ⟨(h v).choose,(h v).choose_spec.1⟩
  have hf (v : OffThinPositiveFreshTickets N G e k a b hSort) :
      OffThinPositiveFreshTicketEncodes v (f v).val := (h v).choose_spec.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro v v' hEq
    exact off_thin_mark_ticket_unique (by omega) v v' (f v).val (hf v) (by rw [hEq]; exact hf v')
  · intro z
    have he' := (hSort e (List.mem_toFinset.mpr (Finset.mem_filter.mp he).2)).ne
    obtain ⟨v,hz⟩ := off_thin_native_fresh_reads_ticket N d J k a b G base e hSort he'
      (by omega) hCut z.val z.property
    exact ⟨v,Subtype.ext (off_thin_ticket_mark_unique v (f v).val z.val (hf v) hz)⟩

theorem off_thin_positive_fresh_actual_card_product
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hG : G.Sublist (physicalCompleteGraph N)) (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hLong : 3≤a+b) (hCut : k+1+a+b≤J) (hDepth : J<d) :
    (offThinPositiveFreshRootRoster N d J G base e (k,a,b)).card =
      ∑ c : OffThinActualTrunk N G e k,∑ p : ↥(offThinTrunkPorts N G e k c),
        ∑ R : ↥(offThinTrunkPortRims N G e k (a+b) hSort c p),
          (offThinTrunkRimFreshTips c p.val.1 p.val.2.1 a R.val).card := by
  have h := Fintype.card_congr (off_thin_positive_fresh_actual_ticket_equiv N d J k a b G
    base e hG hSort he hLong hCut hDepth)
  simpa only [Fintype.card_coe,off_thin_positive_fresh_ticket_card] using h.symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
