module

public import TrueFourCycleThinNativeTapeAdmission
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Remove both endpoint slots from the joined rim. This works for
the two separate zero-arm cases because that arm's start is
already a member of the recorded physical prefix. -/
theorem off_thin_joined_interior_footprint
    (B : Finset ℕ) (s t y : ℕ) (L R : List ℕ) (hs : s∈B) (ht : t∈B)
    (hL : (s::L).getLast?=some y) (hR : (t::R).getLast?=some y)
    (hLong : 0<L.length+R.length) :
    ∃ I : List ℕ, I.length+1=L.length+R.length ∧
      (s::L).dropLast++(t::R).reverse=(s::I)++[t] ∧
      B∪L.toFinset∪R.toFinset=B∪I.toFinset := by
  cases L with
  | nil =>
    have hys : s=y := by simpa using hL
    subst y
    cases R with
    | nil => simp at hLong
    | cons r R =>
      let K := (r::R).dropLast
      have hlast : (r::R).getLast?=some s := by simpa [List.getLast?] using hR
      have hK : K++[s]=r::R := List.dropLast_append_getLast? _ (by simp [hlast])
      refine ⟨K.reverse,by simp only [K,List.length_reverse,List.length_dropLast,List.length_cons,
        List.length_nil,zero_add]; omega,?_,?_⟩
      · have hrev : (r::R).reverse=s::K.reverse := by
          calc
            _ = (K++[s]).reverse := congrArg List.reverse hK.symm
            _ = _ := by simp
        simp only [show [s].dropLast = [] from rfl,List.nil_append,List.reverse_cons,hrev]
      · rw [←hK]
        ext i
        simp only [List.toFinset_nil,Finset.union_empty,Finset.mem_union,List.mem_toFinset,
          List.mem_append,List.mem_reverse,List.mem_singleton]
        exact ⟨fun h=>h.elim Or.inl (fun h=>h.elim Or.inr (fun hi=>Or.inl (hi.symm ▸ hs))),
          fun h=>h.imp_right Or.inl⟩
  | cons l L =>
    let A := (l::L).dropLast
    have hlastL : (l::L).getLast?=some y := by simpa [List.getLast?] using hL
    have hA : A++[y]=l::L := List.dropLast_append_getLast? _ (by simp [hlastL])
    cases R with
    | nil =>
      have hyt : t=y := by simpa using hR
      subst y
      refine ⟨A,by simp only [A,List.length_dropLast,List.length_cons,List.length_nil,Nat.add_zero]; omega,?_,?_⟩
      · simp [List.dropLast_cons_of_ne_nil,A]
      · rw [←hA]
        ext i
        simp only [List.toFinset_nil,Finset.union_empty,Finset.mem_union,List.mem_toFinset,
          List.mem_append,List.mem_singleton]
        exact ⟨fun h=>h.elim Or.inl (fun h=>h.elim Or.inr (fun hi=>Or.inl (hi.symm ▸ ht))),
          fun h=>h.imp_right Or.inl⟩
    | cons r R =>
      let K := (r::R).dropLast
      have hlastR : (r::R).getLast?=some y := by simpa [List.getLast?] using hR
      have hK : K++[y]=r::R := List.dropLast_append_getLast? _ (by simp [hlastR])
      refine ⟨A++(y::K.reverse),by simp only [A,K,List.length_append,List.length_dropLast,
        List.length_cons,List.length_reverse]; omega,?_,?_⟩
      · have hrev : (r::R).reverse=y::K.reverse := by
          calc
            _ = (K++[y]).reverse := congrArg List.reverse hK.symm
            _ = _ := by simp
        simp [List.dropLast_cons_of_ne_nil,hrev,A,List.append_assoc]
      · rw [←hA,←hK]
        ext i
        simp only [Finset.mem_union,List.mem_toFinset,List.mem_append,
          List.mem_cons,List.mem_reverse,List.mem_singleton]
        tauto

/-- The full native loss of one forces equality in each intermediate
cardinality bound. This is the converse of paying the one repeated
meeting label and rules out extra labels from the prefix in the rim. -/
theorem off_thin_joined_card_saturation
    (B : Finset ℕ) (I : List ℕ) (k : ℕ)
    (hB : B.card≤k+2) (hUnion : (B∪I.toFinset).card=k+2+I.length) :
    B.card=k+2 ∧ I.Nodup ∧ Disjoint B I.toFinset := by
  have hI := List.toFinset_card_le (l:=I)
  have hSum := Finset.card_union_add_card_inter B I.toFinset
  have hBC : B.card=k+2 := by omega
  have hIC : I.toFinset.card=I.length := by omega
  have h0 : (B∩I.toFinset).card=0 := by omega
  have hN : I.Nodup := by
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m:=(I:Multiset ℕ))).mp hIC
  exact ⟨hBC,hN,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩


theorem off_thin_link_trace_actual_edges
    (N : ℕ) (G : Graph) (x s : ℕ) (L : List ℕ) (W : DegreeGateWord) (p : Option Offer)
    (hTrace : OffShortAliasRimTrace x s L W)
    (hAllowed : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) (edge x s) p W) :
    (s::L).Chain' (OffThinPhysicalLink G x) := by
  induction L generalizing s W p with
  | nil => exact List.chain'_singleton _
  | cons v L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hTrace
    | cons q W =>
      rcases q with ⟨τ,f⟩
      obtain ⟨hFace,hExit,hsv,hTrace⟩ := hTrace
      subst f
      obtain ⟨hLive,_,hStart,hOut,_,hNext⟩ := hAllowed
      have hXs := edge_mem_faceEdges_iff.mp (mem_faceEdges.mpr hStart)
      have hXv := edge_mem_faceEdges_iff.mp (mem_faceEdges.mpr hOut)
      have hRim : edge s v∈τ.edges := mem_faceEdges.mp
        (edge_mem_faceEdges_iff.mpr ⟨hXs.2.1,hXv.2.1,hsv⟩)
      have hE := eligible_iff_edges.mp (Finset.mem_filter.mp hLive).2
      exact List.chain'_cons.mpr ⟨⟨hXs.2.2,hXv.2.2,hsv,
        List.mem_toFinset.mpr (hE _ hStart),List.mem_toFinset.mpr (hE _ hOut),
        List.mem_toFinset.mpr (hE _ hRim)⟩,ih v W (some τ) hTrace hNext⟩

theorem off_thin_link_join_actual_edges
    (G : Graph) (x s t y : ℕ) (L R : List ℕ)
    (hL : (s::L).getLast?=some y) (hR : (t::R).getLast?=some y)
    (hEdgesL : (s::L).Chain' (OffThinPhysicalLink G x))
    (hEdgesR : (t::R).Chain' (OffThinPhysicalLink G x)) :
    ((s::L).dropLast++(t::R).reverse).Chain' (OffThinPhysicalLink G x) := by
  have hL' : (s::L).dropLast++[y]=s::L := List.dropLast_append_getLast? _ (by simp [hL])
  have hR' : (t::R).dropLast++[y]=t::R := List.dropLast_append_getLast? _ (by simp [hR])
  have hRevEq : (t::R).reverse=[y]++(t::R).dropLast.reverse := by
    calc
      _ = ((t::R).dropLast++[y]).reverse := congrArg List.reverse hR'.symm
      _ = _ := by simp
  have hFlip : (t::R).Chain' (flip (OffThinPhysicalLink G x)) :=
    hEdgesR.imp (fun a b hh=>off_thin_physical_link_symm G x a b hh)
  have hRev := List.chain'_reverse.mpr hFlip
  rw [hRevEq] at hRev ⊢
  rw [←List.append_assoc]
  exact List.Chain'.append_overlap (hL'.symm ▸ hEdgesL) hRev (by simp)

/-- Once the exact native footprint loss has forced an injective
interior, these are precisely the simple-endpoint list masks. -/
theorem off_thin_masks_of_clean_interior (B : Finset ℕ) (s t : ℕ) (I : List ℕ)
    (hs : s∈B) (ht : t∈B) (hI : I.Nodup) (hDisj : Disjoint B I.toFinset) :
    let U := (s::I)++[t]
    (∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
      ¬(i=0 ∧ j=I.length+1) → U[i]≠U[j]) ∧
    (∀ (j : ℕ) (hj : j<U.length), 0<j → j<I.length+1 → U[j]∉B) := by
  intro U
  have hLen : U.length=I.length+2 := by simp [U]
  have hFirst : U[0]'(by omega)=s := by
    unfold U
    rw [List.getElem_append_left (by simp)]
    rfl
  have hLast : U[I.length+1]'(by omega)=t := by
    unfold U
    rw [List.getElem_append_right (by simp)]
    simp
  have hMid (j : ℕ) (hj : j<U.length) (h0 : 0<j) (h1 : j<I.length+1) :
      U[j]=I[j-1]'(by omega) := by
    have hstep : j=(j-1)+1 := by omega
    have hEq : U[(j-1)+1]'(by omega)=I[j-1]'(by omega) := by
      unfold U
      rw [List.getElem_append_left (by simp; omega)]
      rfl
    simpa only [←hstep] using hEq
  have hBan (j : ℕ) (hj : j<U.length) (h0 : 0<j) (h1 : j<I.length+1) : U[j]∉B := by
    rw [hMid j hj h0 h1]
    intro hB
    have hIn : I[j-1]'(by omega)∈I.toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    exact (Finset.disjoint_left.mp hDisj) hB hIn
  refine ⟨?_,hBan⟩
  intro i j hi hj hij hEnd hEq
  by_cases hz : i=0
  · subst i
    rw [hFirst] at hEq
    exact hBan j hj (by omega) (by omega) (hEq ▸ hs)
  · by_cases hlast : j=I.length+1
    · subst j
      rw [hLast] at hEq
      exact hBan i hi (by omega) (by omega) (hEq.symm ▸ ht)
    · rw [hMid i hi (by omega) (by omega),hMid j hj (by omega) (by omega)] at hEq
      exact (List.pairwise_iff_getElem.mp hI) (i-1) (j-1) (by omega) (by omega)
        (by omega) hEq


/-- Read the max possible prefix footprint from the actual offered
types. Differing exits of the last common birth add no vertex. -/
theorem off_thin_common_prefix_footprint_card_le
    (T : Finset Offer) (e : Edge) (P Q : DegreeGateWord)
    (hPair : OffThinCommonPrefixPair P Q) (hP : degreeGateAllowedWord T e none P) :
    (offNativePairFootprint e P Q).card≤2+P.length := by
  have hEq : offRawFaceVerts P=offRawFaceVerts Q := by
    rcases hPair with rfl|⟨D,σ,f,g,_,rfl,rfl⟩
    · rfl
    · simp only [off_raw_faceVerts_append,offRawFaceVerts]
  unfold offNativePairFootprint
  rw [←hEq,Finset.union_assoc,Finset.union_self]
  rw [←off_native_raw_forward_face_footprint T P e none hP]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ({e.1,e.2}:Finset ℕ).card≤2 := by
    simpa using Finset.card_insert_le e.1 ({e.2} : Finset ℕ)
  have h2 : ((degreeGatePhysicalWordLabels e P).map Prod.fst).toFinset.card≤P.length := by
    have h := List.toFinset_card_le (l:=(degreeGatePhysicalWordLabels e P).map Prod.fst)
    simpa using h
  omega

/-- Converse from original allowed words and their paint-loss
identity. The path obtained from the same physical suffixes
satisfies the complete simple-endpoint masks, not only a subset
of the events used in the numerical path bound. -/
theorem off_thin_native_words_read_masked_tape
    (N : ℕ) (G : Graph) (e : Edge) (P Q W V : DegreeGateWord)
    (x s t y : ℕ) (L R : List ℕ)
    (hPair : OffThinCommonPrefixPair P Q)
    (hAW : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none (P++W))
    (hAV : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none (Q++V))
    (hPL : degreeGateWordEnd e P=edge x s) (hPR : degreeGateWordEnd e Q=edge x t)
    (hTraceL : OffShortAliasRimTrace x s L W) (hTraceR : OffShortAliasRimTrace x t R V)
    (hEndL : (s::L).getLast?=some y) (hEndR : (t::R).getLast?=some y)
    (hLong : 0<L.length+R.length)
    (hOne : (offNativePairFootprint e (P++W) (Q++V)).card+1=
      2+P.length+L.length+R.length) :
    let B := offNativePairFootprint e P Q
    ({x,s}:Finset ℕ)⊆B → ({x,t}:Finset ℕ)⊆B →
    ∃ I : List ℕ, I.length+1=L.length+R.length ∧
      (s::L).dropLast++(t::R).reverse=(s::I)++[t] ∧
      B.card=2+P.length ∧
      let U := (s::I)++[t]
      U.Chain' (OffThinPhysicalLink G x) ∧
      (∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
        ¬(i=0 ∧ j=I.length+1) → U[i]≠U[j]) ∧
      (∀ (j : ℕ) (hj : j<U.length), 0<j → j<I.length+1 → U[j]∉B) := by
  intro B hRootsL hRootsR
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨hP,hW⟩ := (degree_gate_allowed_word_append T e none P W).mp hAW
  obtain ⟨_,hV⟩ := (degree_gate_allowed_word_append T e none Q V).mp hAV
  rw [hPL] at hW
  rw [hPR] at hV
  have hs : s∈B := hRootsL (by simp)
  have ht : t∈B := hRootsR (by simp)
  obtain ⟨I,hLen,hJoin,hEq⟩ := off_thin_joined_interior_footprint B s t y L R
    hs ht hEndL hEndR hLong
  have hCard := off_thin_grafted_pair_face_footprint e P Q W V x s t L R
    hTraceL hTraceR hRootsL hRootsR
  change offNativePairFootprint e (P++W) (Q++V)=B∪L.toFinset∪R.toFinset at hCard
  have hUnion : (B∪I.toFinset).card=P.length+2+I.length := by
    rw [hCard,hEq] at hOne
    omega
  obtain ⟨hB,hND,hDisj⟩ := off_thin_joined_card_saturation B I P.length
    (by simpa only [Nat.add_comm] using off_thin_common_prefix_footprint_card_le T e P Q hPair hP) hUnion
  have hEdgesL := off_thin_link_trace_actual_edges N G x s L W _ hTraceL hW
  have hEdgesR := off_thin_link_trace_actual_edges N G x t R V _ hTraceR hV
  have hEdges := off_thin_link_join_actual_edges G x s t y L R hEndL hEndR hEdgesL hEdgesR
  rw [hJoin] at hEdges
  exact ⟨I,hLen,hJoin,by omega,hEdges,off_thin_masks_of_clean_interior B s t I hs ht hND hDisj⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
