module

public import TrueFourCycleIndependentOffFreshNativeTrunkInduction
public import TrueFourCycleIndependentOffFreshActualCutForkShape
public import BookPrivateCavitySameMStaticTrueDegreeGateSpineVisits
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_fresh_actual_child_has_sibling (T : Finset Offer) (e : Edge) (t : Offer)
    (l : Edge) (hFace : e∈t.edges) (hChild : l∈degreeGateFirstChildren e t) :
    ∃ r,degreeGateFirstChildren e t={l,r} ∧ l≠r := by
  let K := degreeGateEdgeCatalog T
  obtain ⟨hPair,hNe⟩ := degree_gate_edge_catalog_children T e t hFace
  change degreeGateFirstChildren e t={K.left e t,K.right e t} at hPair
  change K.left e t≠K.right e t at hNe
  rw [hPair,mem_insert,mem_singleton] at hChild
  rcases hChild with rfl|rfl
  · exact ⟨K.right e t,hPair,hNe⟩
  · exact ⟨K.left e t,hPair.trans (Finset.pair_comm _ _),hNe.symm⟩

/-- The actual allowed shared full word constructs each native relay
frame, including the unchosen child from the very same catalogue.
The base is exactly the two-mark response in its trimmed suffix. -/
theorem off_fresh_build_actual_shared_trunk (T : Finset Offer) (H : DegreeGateWord) :
    ∀ (d : ℕ) (e : Edge) (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ)
      (m n : DegreeGateWordOffer),
    (∀ q,0≤C q) → degreeGateAllowedWord T e p H →
    ∃ R : List ℝ, R.length=H.length ∧
      OffFreshNativeTrunk T (H.length+d) e p C s
        (degreeGatePrependCandidate H m) (degreeGatePrependCandidate H n) R
        (offFreshNativeMixedBit T d (degreeGateWordEnd e H) (degreeGateWordLast p H)
          (C∘degreeGatePrependCandidate H) (degreeGateIncoming C s H) m n) := by
  induction H with
  | nil =>
      intro d e p C s m n _ _
      refine ⟨[],rfl,?_⟩
      simpa [degreeGatePrependCandidate,degreeGateWordEnd,degreeGateWordLast,degreeGateIncoming,
        Function.comp_def] using (OffFreshNativeTrunk.stop (T:=T) d e p C s m n)
  | cons u H ih =>
      obtain ⟨t,l⟩ := u
      intro d e p C s m n hC hW
      obtain ⟨hT,hP,hE,hl,hNe,hTail⟩ := hW
      have ht : t∈degreeGateFirstOffers T e p := mem_filter.mpr ⟨hT,hP,hE⟩
      have hL : l∈degreeGateFirstChildren e t :=
        mem_erase.mpr ⟨hNe,List.mem_toFinset.mpr hl⟩
      obtain ⟨r,hPair,hDistinct⟩ := off_fresh_actual_child_has_sibling T e t l hE hL
      let F := [(t,l)]
      let Z := C∘degreeGatePrependCandidate F
      obtain ⟨R,hR,hUp⟩ := ih d l (some t) Z (C ([],t)) m n (fun q=>hC _) hTail
      have J := OffFreshNativeTrunk.step (T:=T) (H.length+d) e p C s t l r ht
        hPair hDistinct (degreeGatePrependCandidate H m) (degreeGatePrependCandidate H n)
        (hC _) R _ hUp
      let A := ∏ q∈(degreeGateFirstOffers T e p).erase t,
        degreeGateTruth (degreeGateCandidateFailure T (H.length+d) e C s q)
      let V := degreeGateTruth (degreeGateDirectSurvives T (H.length+d) r (some t)
        (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)))
      let head := if 0<C ([],t) ∧ C ([],t)≤s then A*V else 0
      refine ⟨head :: R, by simp [hR], ?_⟩
      have hm : degreeGatePrependCandidate F (degreeGatePrependCandidate H m)=
          degreeGatePrependCandidate ((t,l)::H) m :=
        congrFun (off_fresh_prepend_candidate_comp F H) m
      have hn : degreeGatePrependCandidate F (degreeGatePrependCandidate H n)=
          degreeGatePrependCandidate ((t,l)::H) n :=
        congrFun (off_fresh_prepend_candidate_comp F H) n
      have hZ : Z∘degreeGatePrependCandidate H=C∘degreeGatePrependCandidate ((t,l)::H) :=
        funext (fun q=>congrArg C (congrFun (off_fresh_prepend_candidate_comp F H) q))
      dsimp only [F] at hm hn
      rw [hm,hn,hZ] at J
      have hE' : degreeGateWordEnd e ((t,l)::H)=degreeGateWordEnd l H :=
        degree_gate_word_end_append e [(t,l)] H
      have hP' : degreeGateWordLast p ((t,l)::H)=degreeGateWordLast (some t) H :=
        degree_gate_word_last_append p [(t,l)] H
      simpa only [hE',hP',degreeGateIncoming,List.length_cons,Nat.succ_add,Nat.add_succ] using J

#print axioms off_fresh_build_actual_shared_trunk
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
