module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_oriented_right_injective (T : Finset Offer) (e : ℕ×ℕ)
    (p : Option Offer) (A V W : DegreeGateWord) (k : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V) (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (hAV : ∀ i<k, DegreeGateSharedIndex A V i)
    (hAW : ∀ i<k, DegreeGateSharedIndex A W i)
    (hBit : degreeGateOrientedLastBit e (k-1) V = degreeGateOrientedLastBit e (k-1) W)
    (hSuffix : degreeGateOrientedSuffix e k V = degreeGateOrientedSuffix e k W) : V = W := by
  cases k with
  | zero =>
    exact degree_gate_oriented_words_injective T e p V W hV hW
      (by simpa [degreeGateOrientedSuffix,degreeGateOrientedEnd] using hSuffix)
  | succ i =>
    obtain ⟨_,hvi,hav⟩ := hAV i (Nat.lt_succ_self _)
    obtain ⟨_,hwi,haw⟩ := hAW i (Nat.lt_succ_self _)
    have hVW : degreeGateAncestorAt V ⟨i,hvi⟩ = degreeGateAncestorAt W ⟨i,hwi⟩ :=
      hav.symm.trans haw
    have hPre : V.take i = W.take i := congrArg Prod.fst hVW
    have hT : V[i].1 = W[i].1 := congrArg Prod.snd hVW
    have hSpec (X : DegreeGateWord) (hX : degreeGateAllowedWord T (degreeGateOrderedState e) p X) (hi : i<X.length) :
        degreeGateOrderedState (degreeGateOrientedEnd e (X.take i)) ∈ X[i].1.edges ∧
          X[i].2 ∈ degreeGateFirstChildren (degreeGateOrderedState (degreeGateOrientedEnd e (X.take i))) X[i].1 := by
      have hD := degree_gate_oriented_take_allowed T e p X i hX
      rw [List.drop_eq_getElem_cons hi] at hD
      obtain ⟨_,_,he,hx,hn,_⟩ := hD.2
      exact ⟨he,mem_erase.mpr ⟨hn,List.mem_toFinset.mpr hx⟩⟩
    have hsV := hSpec V hV hvi
    have hsW := hSpec W hW hwi
    rw [←hPre] at hsW
    have hBit' : degreeGateOrientedLastBit e i V = degreeGateOrientedLastBit e i W := hBit
    rw [degree_gate_oriented_lastbit_eq e i V hvi,
      degree_gate_oriented_lastbit_eq e i W hwi, ←hPre] at hBit'
    have hLabel : degreeGateOrientedLabel (degreeGateOrientedEnd e (V.take i)) V[i] =
      degreeGateOrientedLabel (degreeGateOrientedEnd e (V.take i)) W[i] := by
      apply Prod.ext _ hBit'
      exact congrArg (degreeGateThird (degreeGateOrderedState (degreeGateOrientedEnd e (V.take i)))) hT
    have hStep := degree_gate_oriented_step_injective _ _ _
      hsV.1 hsW.1 hsV.2 hsW.2 hLabel
    have hTk : V.take (i+1) = W.take (i+1) := by
      rw [List.take_succ_eq_append_getElem hvi,List.take_succ_eq_append_getElem hwi,hPre,hStep]
    have hD₁ := degree_gate_oriented_take_allowed T e p V (i+1) hV
    have hD₂ := degree_gate_oriented_take_allowed T e p W (i+1) hW
    rw [←hTk] at hD₂
    have hDrop : V.drop (i+1) = W.drop (i+1) := by
      apply degree_gate_oriented_words_injective T _ _ _ _ hD₁.2 hD₂.2
      unfold degreeGateOrientedSuffix at hSuffix
      rw [←hTk] at hSuffix
      exact hSuffix
    rw [←List.take_append_drop (i+1) V, ←List.take_append_drop (i+1) W, hTk, hDrop]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
