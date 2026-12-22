module

public import TrueFourCycleThinPairedLinkChains
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The common history is recorded through the last birth. At that
birth the actual two exits may differ. -/
def OffThinCommonPrefixPair (P Q : DegreeGateWord) : Prop :=
  P=Q ∨ ∃ (D : DegreeGateWord) (σ : Offer) (e f : Edge),
    e≠f ∧ P=D++[(σ,e)] ∧ Q=D++[(σ,f)]

theorem off_thin_common_prefix_pair_length {P Q : DegreeGateWord}
    (h : OffThinCommonPrefixPair P Q) : P.length=Q.length := by
  rcases h with rfl|⟨D,σ,e,f,_,rfl,rfl⟩ <;> simp

theorem off_thin_common_prefix_pair_cut (P Q W V : DegreeGateWord)
    (h : OffThinCommonPrefixPair P Q)
    (hHead : P=Q → W.head?.map Prod.fst≠V.head?.map Prod.fst) :
    ∀ i,DegreeGateSharedIndex (P++W) (Q++V) i↔i<P.length := by
  rcases h with rfl|⟨D,σ,e,f,hef,rfl,rfl⟩
  · exact off_thin_shared_cut_distinct_next_type P W V (hHead rfl)
  · simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_cons,
        List.length_nil,Nat.zero_add]
      using off_thin_shared_cut_distinct_last_exits D W V σ e f hef

/-- If two arm-link words start at the same physical exit, different
next rim coordinates imply different live offered types. -/
theorem off_thin_link_trace_distinct_heads (G : Graph) (x s : ℕ)
    (L R : List ℕ) (W V : DegreeGateWord)
    (hL : OffShortAliasRimTrace x s L W) (hR : OffShortAliasRimTrace x s R V)
    (hLL : (s::L).IsChain (OffThinPhysicalLink G x))
    (hRR : (s::R).IsChain (OffThinPhysicalLink G x))
    (hHead : L.head?≠R.head?) :
    W.head?.map Prod.fst≠V.head?.map Prod.fst := by
  cases L with
  | nil =>
    cases W with
    | nil =>
      cases R with
      | nil => exact (hHead rfl).elim
      | cons r R =>
        cases V <;> simp_all [OffShortAliasRimTrace]
    | cons w W => simp [OffShortAliasRimTrace] at hL
  | cons l L =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hL
    | cons w W =>
      cases R with
      | nil => cases V <;> simp_all [OffShortAliasRimTrace]
      | cons r R =>
        cases V with
        | nil => simp [OffShortAliasRimTrace] at hR
        | cons v V =>
          intro h
          have he : w.1=v.1 := by simpa using h
          have hSet : ({x,s,l}:Finset ℕ)={x,s,r} := hL.1.symm.trans ((congrArg faceVerts he).trans hR.1)
          have hl := (List.isChain_cons_cons.mp hLL).1
          have hMem : l∈({x,s,r}:Finset ℕ) := hSet ▸ (by simp)
          have hlr : l=r := by
            simpa [hl.2.1.symm,hl.2.2.1.symm] using hMem
          exact hHead (by simp [hlr])

/-- The head read from a nonempty reached list equals coordinate
one of any containing forward tape. -/
theorem off_thin_first_reached_eq_getElem {I : Type*} (U : List I) (s : I) (L : List I)
    (hP : s::L <+: U) (l : I) (hl : L.head?=some l) (h1 : 1<U.length) :
    U[1]=l := by
  obtain ⟨A,hA⟩ := hP
  cases L with
  | nil => simp at hl
  | cons y L =>
    have hy : y=l := by simpa using hl
    subst U
    exact hy

theorem off_thin_joined_distinct_heads {I : Type*} (U L R : List I) (s t : I)
    (hL : s::L <+: U) (hR : t::R <+: U.reverse)
    (hLen : U.length=L.length+R.length+1) (hLong : 3≤L.length+R.length)
    (hRep : ∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
      ¬(i=0 ∧ j+1=U.length) → U[i]≠U[j]) :
    L.head?≠R.head? := by
  intro he
  cases L with
  | nil =>
    cases R with
    | nil => simp at hLong
    | cons y R => simp at he
  | cons l L =>
    cases R with
    | nil => simp at he
    | cons r R =>
      have hlr : l=r := by simpa using he
      have hLU : U[1]'(by omega)=l :=
        off_thin_first_reached_eq_getElem U s _ hL l rfl (by omega)
      have hRU : U.reverse[1]'(by simp; omega)=r :=
        off_thin_first_reached_eq_getElem U.reverse t _ hR r rfl (by simp; omega)
      rw [List.getElem_reverse] at hRU
      have hn := hRep 1 (U.length-1-1) (by omega) (by omega) (by omega) (by omega)
      exact hn (hLU.trans (hlr.trans hRU.symm))


theorem off_thin_link_chain_has_physical_edges (G : Graph) (x s : ℕ)
    (p : Option ℕ) (L : List ℕ) (h : OffThinLinkChain G x s p L) :
    (s::L).IsChain (OffThinPhysicalLink G x) := by
  induction L generalizing s p with
  | nil => exact List.isChain_singleton _
  | cons y L ih =>
    obtain ⟨hxs,hxy,hsy,_,hs,hy,hLink,hTail⟩ := h
    exact List.isChain_cons_cons.mpr
      ⟨⟨hxs,hxy,hsy,hs,hy,hLink⟩,ih y (some s) hTail⟩

theorem off_thin_arm_prefixes_of_join {I : Type*} (U L R : List I) (s t y : I)
    (hEndL : (s::L).getLast?=some y) (hEndR : (t::R).getLast?=some y)
    (hJoin : U=(s::L).dropLast++(t::R).reverse) :
    s::L <+: U ∧ t::R <+: U.reverse := by
  have hL : (s::L).dropLast++[y]=s::L :=
    List.dropLast_append_getLast? _ (by simp [hEndL])
  have hR : (t::R).dropLast++[y]=t::R :=
    List.dropLast_append_getLast? _ (by simp [hEndR])
  have hRev : (t::R).reverse=y::(t::R).dropLast.reverse := by
    calc
      _ = ((t::R).dropLast++[y]).reverse := congrArg List.reverse hR.symm
      _ = _ := by simp
  constructor
  · refine ⟨(t::R).dropLast.reverse,?_⟩
    rw [hJoin,hRev]
    simpa only [List.append_assoc,List.singleton_append] using
      congrArg (fun l => l ++ (t::R).dropLast.reverse) hL.symm
  · refine ⟨(s::L).dropLast.reverse,?_⟩
    rw [hJoin,List.reverse_append,List.reverse_reverse]

/-- No native root, word, or tilt is changed when an actual clean
joined rim is grafted at the common prefix. The two original word
lengths and common count are part of the result. -/
theorem off_thin_joined_graft_original_words
    (N J : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (e : Edge) (P Q : DegreeGateWord) (x s t y : ℕ) (p q : Option ℕ)
    (U L R : List ℕ) (hPair : OffThinCommonPrefixPair P Q)
    (hP : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none P)
    (hQ : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none Q)
    (hPL : degreeGateWordEnd e P=edge x s) (hPR : degreeGateWordEnd e Q=edge x t)
    (hST : P=Q → s=t)
    (hParentL : OffThinLinkParent x s p (degreeGateWordLast none P))
    (hParentR : OffThinLinkParent x t q (degreeGateWordLast none Q))
    (hEndL : (s::L).getLast?=some y) (hEndR : (t::R).getLast?=some y)
    (hJoin : U=(s::L).dropLast++(t::R).reverse)
    (hLong : 3≤L.length+R.length) (hJ : P.length+L.length+R.length≤J)
    (hLen : U.length=L.length+R.length+1)
    (hEdges : U.IsChain (OffThinPhysicalLink G x))
    (hRep : ∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
      ¬(i=0 ∧ j+1=U.length) → U[i]≠U[j])
    (hB : (offNativePairFootprint e P Q).card=2+P.length)
    (hF : (offNativePairFootprint e P Q ∪ L.toFinset ∪ R.toFinset).card+1
      = (offNativePairFootprint e P Q).card+L.length+R.length)
    (hRootsL : ({x,s}:Finset ℕ)⊆offNativePairFootprint e P Q)
    (hRootsR : ({x,t}:Finset ℕ)⊆offNativePairFootprint e P Q)
    (hp : ∀ z∈p,z∈offNativePairFootprint e P Q)
    (hq : ∀ z∈q,z∈offNativePairFootprint e P Q)
    (hBan : ∀ (j : ℕ) (hj : j<U.length), 0<j → j+1<U.length →
      U[j]∉offNativePairFootprint e P Q) :
    let T := liveProposals (physicalCompleteOffers N) G
    ∃ W V : DegreeGateWord,
      OffShortAliasRimTrace x s L W ∧ OffShortAliasRimTrace x t R V ∧
      W.length=L.length ∧ V.length=R.length ∧
      degreeGateAllowedWord T e none (P++W) ∧ degreeGateAllowedWord T e none (Q++V) ∧
      degreeGateWordEnd e (P++W)=edge x y ∧ degreeGateWordEnd e (Q++V)=edge x y ∧
      (∀ i,DegreeGateSharedIndex (P++W) (Q++V) i↔i<P.length) ∧
      P++W≠Q++V ∧ (offNativePairFootprint e (P++W) (Q++V)).card+1=
        2+P.length+L.length+R.length := by
  intro T
  have hTwo : OffThinNoTwoStepReturn U := by
    intro i hi
    exact hRep i (i+2) (by omega) hi (by omega) (by omega)
  obtain ⟨hLinkL,hLinkR⟩ := off_thin_link_chains_of_join G x s t y p q
    (offNativePairFootprint e P Q) U L R hEndL hEndR hJoin (by omega)
    hEdges hTwo hp hq hBan
  obtain ⟨W,hW,hAW,hWL,hEndW⟩ := off_thin_link_chain_graft N G hG x s p
    (degreeGateWordLast none P) L hParentL hLinkL
  obtain ⟨V,hV,hAV,hVL,hEndV⟩ := off_thin_link_chain_graft N G hG x t q
    (degreeGateWordLast none Q) R hParentR hLinkR
  have hCut := off_thin_common_prefix_pair_cut P Q W V hPair (fun hPQ=>by
    have hst := hST hPQ
    subst t
    obtain ⟨hLeft,hRight⟩ := off_thin_arm_prefixes_of_join U L R s s y hEndL hEndR hJoin
    exact off_thin_link_trace_distinct_heads G x s L R W V hW hV
      (off_thin_link_chain_has_physical_edges G x s p L hLinkL)
      (off_thin_link_chain_has_physical_edges G x s q R hLinkR)
      (off_thin_joined_distinct_heads U L R s s hLeft hRight hLen hLong hRep))
  have hNewL : degreeGateAllowedWord T e none (P++W) := by
    apply (degree_gate_allowed_word_append T e none P W).mpr
    exact ⟨hP,hPL.symm ▸ hAW⟩
  have hNewR : degreeGateAllowedWord T e none (Q++V) := by
    apply (degree_gate_allowed_word_append T e none Q V).mpr
    exact ⟨hQ,hPR.symm ▸ hAV⟩
  have hEndWL : L.getLast?.getD s=y := by
    cases L <;> simpa [List.getLast?] using hEndL
  have hEndVR : R.getLast?.getD t=y := by
    cases R <;> simpa [List.getLast?] using hEndR
  have hNe : P++W≠Q++V := by
    intro he
    have hEq := congrArg List.length he
    have hSame := off_thin_common_prefix_pair_length hPair
    simp only [List.length_append,hWL,hVL] at hEq
    have hi : P.length<(P++W).length := by simp only [List.length_append,hWL]; omega
    have hj : P.length<(Q++V).length := by simpa only [←he] using hi
    have hSelf : DegreeGateSharedIndex (P++W) (Q++V) P.length := by
      refine ⟨hi,hj,?_⟩
      simp only [degreeGateAncestorAt,he]
    exact (Nat.lt_irrefl _) ((hCut _).mp hSelf)
  refine ⟨W,V,hW,hV,hWL,hVL,hNewL,hNewR,?_,?_,hCut,hNe,?_⟩
  · rw [degree_gate_word_end_append,hPL,hEndW,hEndWL]
  · rw [degree_gate_word_end_append,hPR,hEndV,hEndVR]
  · rw [off_thin_grafted_pair_face_footprint e P Q W V x s t L R hW hV hRootsL hRootsR,hF,hB]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
