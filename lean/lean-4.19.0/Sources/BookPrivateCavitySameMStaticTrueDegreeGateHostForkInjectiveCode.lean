module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkRecognize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_oriented_suffix_eq_drop (e : ℕ×ℕ) (k : ℕ) (W : DegreeGateWord) :
    degreeGateOrientedSuffix e k W=(degreeGateOrientedWords e W).drop k := by
  unfold degreeGateOrientedSuffix
  conv_rhs => rw [←List.take_append_drop k W,degree_gate_oriented_words_append]
  have hLen : (degreeGateOrientedWords e (W.take k)).length=min k W.length := by simp
  by_cases hk : k≤W.length
  · let A := degreeGateOrientedWords e (W.take k)
    let B := degreeGateOrientedWords (degreeGateOrientedEnd e (W.take k)) (W.drop k)
    have hA : A.length=k := hLen.trans (Nat.min_eq_left hk)
    have H := List.drop_left (l₁:=A) (l₂:=B)
    rw [hA] at H
    exact H.symm
  · have hW : W.length≤k := le_of_not_ge hk
    rw [List.drop_of_length_le hW]
    simp [List.drop_of_length_le, Nat.min_eq_right hW,hW,degreeGateOrientedWords]

theorem degree_gate_fork_word_pair_injective (T : Finset Offer) (e : ℕ×ℕ) (p : Option Offer)
    (V W V' W' : DegreeGateWord) (k : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (hV' : degreeGateAllowedWord T (degreeGateOrderedState e) p V')
    (hW' : degreeGateAllowedWord T (degreeGateOrderedState e) p W')
    (hLen : V.length=V'.length)
    (hShared : ∀ i<k,DegreeGateSharedIndex V W i)
    (hShared' : ∀ i<k,DegreeGateSharedIndex V' W' i)
    (hBit : degreeGateOrientedLastBit e (k-1) W=degreeGateOrientedLastBit e (k-1) W')
    (hCode : degreeGatePhysicalForkMergedLabels e V W k =
      degreeGatePhysicalForkMergedLabels e V' W' k) : V=V' ∧ W=W' := by
  have hLeft := congrArg (List.take V.length) hCode
  unfold degreeGatePhysicalForkMergedLabels at hLeft hCode
  rw [←degree_gate_oriented_words_length e V,List.take_left] at hLeft
  have hL : (degreeGateOrientedWords e V').length=(degreeGateOrientedWords e V).length := by simpa using hLen.symm
  rw [←hL,List.take_left] at hLeft
  have hA := degree_gate_oriented_words_injective T e p V V' hV hV' hLeft
  subst V'
  have hRight := List.append_cancel_left hCode
  rw [←degree_gate_oriented_suffix_eq_drop,←degree_gate_oriented_suffix_eq_drop] at hRight
  exact ⟨rfl,degree_gate_oriented_right_injective T e p V W W' k hW hW' hShared hShared' hBit hRight⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
