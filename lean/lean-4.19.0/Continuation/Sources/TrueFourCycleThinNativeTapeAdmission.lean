module

public import TrueFourCycleThinJoinedNativeClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Exact forward admission from a simple endpoint list and a fixed
actual common prefix. The native fresh fibre is the full actual
incident row on the reconstructed pair, with its own coefficients. -/
theorem off_thin_masked_list_native_fresh_fibre
    (N d J : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (base : Offer) (e : Edge) (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (P Q : DegreeGateWord) (x s t : ℕ) (p q : Option ℕ)
    (I : List ℕ) (a b : ℕ)
    (hLen : I.length+1=a+b) (hLong : 3≤a+b) (hCut : P.length+a+b≤J) (hDepth : J<d)
    (hPair : OffThinCommonPrefixPair P Q)
    (hP : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none P)
    (hQ : degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e none Q)
    (hPL : degreeGateWordEnd e P=edge x s) (hPR : degreeGateWordEnd e Q=edge x t)
    (hST : P=Q → s=t)
    (hParentL : OffThinLinkParent x s p (degreeGateWordLast none P))
    (hParentR : OffThinLinkParent x t q (degreeGateWordLast none Q)) :
    let U := (s::I)++[t]
    let B := offNativePairFootprint e P Q
    B.card=2+P.length →
    ({x,s}:Finset ℕ)⊆B → ({x,t}:Finset ℕ)⊆B →
    (∀ z∈p,z∈B) → (∀ z∈q,z∈B) →
    U.IsChain (OffThinPhysicalLink G x) →
    (∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
      ¬(i=0 ∧ j=I.length+1) → U[i]≠U[j]) →
    (∀ (j : ℕ) (hj : j<U.length), 0<j → j<I.length+1 → U[j]∉B) →
    ∃ (L R : List ℕ) (y : ℕ) (W V : DegreeGateWord),
      L.length=a ∧ R.length=b ∧
      (s::L).getLast?=some y ∧ (t::R).getLast?=some y ∧
      U=(s::L).dropLast++(t::R).reverse ∧
      OffShortAliasRimTrace x s L W ∧ OffShortAliasRimTrace x t R V ∧
      let f := edge x y
      offThinNativeFreshWordFibre N d (P.length+a) (P.length+b) P.length (J+1)
          G base e (P++W) (Q++V)=
        offShortActualCompleteFreshTipRow (liveProposals (physicalCompleteOffers N) G)
          e (P++W) (Q++V) f.1 f.2 := by
  intro U B hB hRootsL hRootsR hp hq hEdges hRep hBan
  obtain ⟨hND,hDisj⟩ := off_thin_masked_middle_nodup_disjoint s t B I hRep hBan
  have hs : s∈B := hRootsL (by simp)
  have ht : t∈B := hRootsR (by simp)
  obtain ⟨L,R,y,hL,hR,hEndL,hEndR,hF,hJoin⟩ :=
    off_thin_masked_split_footprint B s t I a b hLen hs ht hND
      (by
        have hEq : @List.toFinset ℕ (fun a b => Classical.propDecidable (a = b)) I = I.toFinset :=
          congrArg (fun d : DecidableEq ℕ => @List.toFinset ℕ d I) (Subsingleton.elim _ _)
        rw [← hEq]
        exact hDisj)
  have hUlen : U.length=I.length+2 := by simp [U]
  obtain ⟨W,V,hW,hV,hWL,hVL,hAW,hAV,hEW,hEV,hBorn,hNe,hOne⟩ :=
    off_thin_joined_graft_original_words N J G hG e P Q x s t y p q U L R hPair
      hP hQ hPL hPR hST hParentL hParentR hEndL hEndR hJoin
      (by rwa [hL,hR]) (by rwa [hL,hR]) (by rw [hUlen,hL,hR]; omega) hEdges
      (fun i j hi hj hij hNo=>hRep i j hi hj hij (by rw [hUlen] at hNo; omega))
      hB (by rw [hL,hR]; exact hF) hRootsL hRootsR hp hq
      (fun j hj hp ht=>hBan j hj hp (by omega))
  refine ⟨L,R,y,W,V,hL,hR,hEndL,hEndR,hJoin,hW,hV,?_⟩
  let f := edge x y
  have hFin : canonicalEdge f.1 f.2=f := by
    have hle : f.1≤f.2 := by unfold f edge; exact min_le_max
    exact Prod.ext (min_eq_left hle) (max_eq_right hle)
  have hPQ := off_thin_common_prefix_pair_length hPair
  have hLenL : (P++W).length=P.length+a := by simp [hWL,hL]
  have hLenR : (Q++V).length=P.length+b := by simp [hVL,hR,hPQ]
  have hSmall : (P.length+a-P.length)+(P.length+b-P.length)<J+1 := by omega
  have hFoot : (offNativePairFootprint e (P++W) (Q++V)).card+1=
      2+(P.length+a)+(P.length+b-P.length) := by omega
  have hFibre := off_thin_native_fresh_word_fibre_eq N d
    (P.length+a) (P.length+b) P.length (J+1) G base e (P++W) (Q++V)
    he hLenL hLenR (by omega) (by omega) (by omega) (by omega) hSmall
    hNe hBorn hAW hAV (hEV.trans hEW.symm) hFoot
  rw [hEW] at hFibre
  exact hFibre hFin

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
