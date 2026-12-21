module

public import TrueFourCycleIndependentOffFreshFixedPortRead
public import TrueFourCycleIndependentOffFreshSeamlessDecode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The joined loop with its ordered split determines both outward
arm reads, including the case that one arm does not move. Do not
reconstruct the second arm in return orientation. -/
theorem off_fresh_join_top_pair_injective
    (L R L' R' : List ℕ) (v v' x y : ℕ) (A B A' B' : List ℕ)
    (hL : L++[v]=x::A) (hR : (v::R).reverse=y::B)
    (hL' : L'++[v']=x::A') (hR' : (v'::R').reverse=y::B')
    (hLen : L.length=L'.length)
    (hPath : offFreshJoin L R v=offFreshJoin L' R' v') :
    A=A' ∧ B=B' := by
  have hDec := off_fresh_join_decode L R v
  have hDec' := off_fresh_join_decode L' R' v'
  constructor
  · have hEq := congrArg (List.take (L.length+1)) hPath
    rw [hDec.1, show (offFreshJoin L' R' v').take (L.length+1)=L'++[v'] by rw [hLen,hDec'.1],
      hL,hL'] at hEq
    exact (List.cons.inj hEq).2
  · have hEq := congrArg (fun w : List ℕ => (w.drop L.length).reverse) hPath
    change ((offFreshJoin L R v).drop L.length).reverse =
      ((offFreshJoin L' R' v').drop L.length).reverse at hEq
    rw [hDec.2.1,show ((offFreshJoin L' R' v').drop L.length).reverse = (v'::R').reverse by
      rw [hLen,hDec'.2.1],hR,hR'] at hEq
    exact (List.cons.inj hEq).2

/-- At fixed trunk and port data, the same joined path and same live
terminal offer cannot encode two different native marked objects. -/
theorem off_fresh_native_two_arm_read_injective
    (T : Finset Offer) (e : ℕ×ℕ) (p : Option Offer)
    (V W V' W' : DegreeGateWord) (k₁ k₂ : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (hV' : degreeGateAllowedWord T (degreeGateOrderedState e) p V')
    (hW' : degreeGateAllowedWord T (degreeGateOrderedState e) p W')
    (hPrefixV : V.take k₁=V'.take k₁) (hPrefixW : W.take k₂=W'.take k₂)
    (hBitsV : (degreeGateOrientedSuffix e k₁ V).map Prod.snd=(degreeGateOrientedSuffix e k₁ V').map Prod.snd)
    (hBitsW : (degreeGateOrientedSuffix e k₂ W).map Prod.snd=(degreeGateOrientedSuffix e k₂ W').map Prod.snd)
    (L R L' R' : List ℕ) (v v' x y : ℕ)
    (hL : L++[v]=x::(degreeGateOrientedSuffix e k₁ V).map Prod.fst)
    (hR : (v::R).reverse=y::(degreeGateOrientedSuffix e k₂ W).map Prod.fst)
    (hL' : L'++[v']=x::(degreeGateOrientedSuffix e k₁ V').map Prod.fst)
    (hR' : (v'::R').reverse=y::(degreeGateOrientedSuffix e k₂ W').map Prod.fst)
    (hLen : L.length=L'.length)
    (hPath : offFreshJoin L R v=offFreshJoin L' R' v') :
    V=V' ∧ W=W' := by
  obtain ⟨hReadV,hReadW⟩ := off_fresh_join_top_pair_injective L R L' R' v v' x y _ _ _ _
    hL hR hL' hR' hLen hPath
  exact ⟨off_fresh_actual_rooted_word_of_prefix_and_reads T e p V V' k₁ hV hV' hPrefixV hReadV hBitsV,
    off_fresh_actual_rooted_word_of_prefix_and_reads T e p W W' k₂ hW hW' hPrefixW hReadW hBitsW⟩

#print axioms off_fresh_native_two_arm_read_injective
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
