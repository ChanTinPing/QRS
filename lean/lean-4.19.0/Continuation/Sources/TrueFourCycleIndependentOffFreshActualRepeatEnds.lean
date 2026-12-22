module

public import TrueFourCycleIndependentOffFreshRepeatSuffix
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRepeatSector
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Instantiate the two suffixes with the two real marked-resource
addresses. The common physical terminal stop comes from the sole
formal repeat and the actual parent incidences, not as an additional
same-end assumption. -/
theorem off_fresh_actual_marked_repeat_ends
    (A : Finset Offer) (G : Graph) (C : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart C) (hT : degreeGateTyped C (liveProposals A G))
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (U : Set ℕ) (a b c i j x y : ℕ)
    (hRep : OffFreshSolePair C.φ U b c)
    (hML : degreeGateBirthParent m=(a,b) ∨ degreeGateBirthParent m=(b,a))
    (hNR : degreeGateBirthParent n=(a,c) ∨ degreeGateBirthParent n=(c,a))
    (hx : x≠C.φ a) (hy : y≠C.φ a)
    (hxG : canonicalEdge (C.φ a) x∈G) (hyG : canonicalEdge (C.φ a) y∈G) :
    let e := (C.φ 0,C.φ 1)
    let p := degreeGateBirthParent m
    let q := degreeGateBirthParent n
    let V := degreeGateResourceAddress C hs p (C.live m hm).1
    let W := degreeGateResourceAddress C hs q (C.live n hn).1
    degreeGateOrientedEnd e (V.take i)=(C.φ a,x) →
    degreeGateOrientedEnd e (W.take j)=(C.φ a,y) →
    (∀ z∈(degreeGateOrientedWords e V).drop i,z.2=true) →
    (∀ z∈(degreeGateOrientedWords e W).drop j,z.2=true) →
    (offFreshNativeSuffixWalk e i V x).getLast?=some (C.φ b) ∧
    (offFreshNativeSuffixWalk e j W y).getLast?=some (C.φ c) ∧
    (offFreshNativeSuffixWalk e i V x).IsChain (offFreshPhysicalLink G (C.φ a)) ∧
    (offFreshNativeSuffixWalk e j W y).IsChain (offFreshPhysicalLink G (C.φ a)) := by
  intro e p q V W hStartV hStartW hBitV hBitW
  let T := liveProposals A G
  have hElig (t : Offer) (ht : t∈T) : Eligible G t := (mem_filter.mp ht).2
  have hV := degree_gate_address_allowed C hs T hT p (C.live m hm).1
  have hW := degree_gate_address_allowed C hs T hT q (C.live n hn).1
  have hMV := degree_gate_address_current C hs p (C.live m hm).1
  have hNW := degree_gate_address_current C hs q (C.live n hn).1
  change degreeGateWordEnd (degreeGateOrderedState e) V=degreeGatePaintEdge C.φ p at hMV
  change degreeGateWordEnd (degreeGateOrderedState e) W=degreeGatePaintEdge C.φ q at hNW
  have hPair := off_fresh_same_focus_from_chart C a b c p q hML hNR hRep.2.2.2.1
  have hSame := hMV.trans (hPair.1.trans (hPair.2.symm.trans hNW.symm))
  obtain ⟨v,hVEnd,hWEnd,hVLink,hWLink,hEnd⟩ :=
    off_fresh_native_two_suffix_same_end G T hElig e none V W i j (C.φ a) x y
      hV hW hStartV hStartW hx hy hxG hyG hBitV hBitW hSame
  have hEqV : v=C.φ b :=
    off_fresh_fixed_anchor_state_injective (C.φ a) (hEnd.symm.trans (hMV.trans hPair.1))
  have hEqW : v=C.φ c := hEqV.trans hRep.2.2.2.1
  exact ⟨hEqV ▸ hVEnd,hEqW ▸ hWEnd,hVLink,hWLink⟩

#print axioms off_fresh_actual_marked_repeat_ends
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
