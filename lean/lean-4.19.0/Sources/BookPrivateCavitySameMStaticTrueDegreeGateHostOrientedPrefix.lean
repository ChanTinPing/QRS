module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedCode
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateOrientedEnd : (ℕ×ℕ) → DegreeGateWord → ℕ×ℕ
  | e, [] => e
  | e,z::W => degreeGateOrientedEnd (degreeGateOrientedNext e (degreeGateOrientedLabel e z)) W

theorem degree_gate_oriented_end_sound (T : Finset Offer) (e : ℕ×ℕ) (p : Option Offer)
    (W : DegreeGateWord) (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W) :
    degreeGateOrderedState (degreeGateOrientedEnd e W) =
      degreeGateWordEnd (degreeGateOrderedState e) W := by
  induction W generalizing e p with
  | nil => rfl
  | cons z W ih =>
    obtain ⟨_,_,hz,hz₀,hz₁,hW⟩ := hW
    let f := degreeGateOrientedNext e (degreeGateOrientedLabel e z)
    have hz' : z.2∈degreeGateFirstChildren (degreeGateOrderedState e) z.1 :=
      mem_erase.mpr ⟨hz₁,List.mem_toFinset.mpr hz₀⟩
    have hF : degreeGateOrderedState f=z.2 := degree_gate_oriented_child_sound _ _ hz hz'
    change degreeGateOrderedState (degreeGateOrientedEnd f W)=_
    rw [ih f (some z.1) (hF.symm ▸ hW),hF]
    exact (degree_gate_word_end_append (degreeGateOrderedState e) [z] W).symm

theorem degree_gate_oriented_words_append (e : ℕ×ℕ) (A B : DegreeGateWord) :
    degreeGateOrientedWords e (A++B) = degreeGateOrientedWords e A ++
      degreeGateOrientedWords (degreeGateOrientedEnd e A) B := by
  induction A generalizing e with
  | nil => rfl
  | cons z A ih => simp [degreeGateOrientedWords,degreeGateOrientedEnd,ih]

def degreeGateOrientedSuffix (e : ℕ×ℕ) (k : ℕ) (V : DegreeGateWord) :=
  degreeGateOrientedWords (degreeGateOrientedEnd e (V.take k)) (V.drop k)

def degreeGateOrientedLastBit (e : ℕ×ℕ) (i : ℕ) (V : DegreeGateWord) : Bool :=
  (degreeGateOrientedWords e V)[i]?.map Prod.snd |>.getD false

theorem degree_gate_oriented_lastbit_eq (e : ℕ×ℕ) (i : ℕ) (V : DegreeGateWord)
    (hV : i<V.length) :
    degreeGateOrientedLastBit e i V =
      (degreeGateOrientedLabel (degreeGateOrientedEnd e (V.take i)) V[i]).2 := by
  unfold degreeGateOrientedLastBit
  conv_lhs => rw [←List.take_append_drop i V,degree_gate_oriented_words_append,
    List.drop_eq_getElem_cons hV, degreeGateOrientedWords]
  have hL : (degreeGateOrientedWords e (V.take i)).length = i := by simp [Nat.min_eq_left hV.le]
  simp [List.getElem?_append_right, hL]

theorem degree_gate_oriented_take_allowed (T : Finset Offer) (e : ℕ×ℕ)
    (p : Option Offer) (V : DegreeGateWord) (i : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V) :
    degreeGateAllowedWord T (degreeGateOrderedState e) p (V.take i) ∧
      degreeGateAllowedWord T (degreeGateOrderedState (degreeGateOrientedEnd e (V.take i)))
        (degreeGateWordLast p (V.take i)) (V.drop i) := by
  have H := (degree_gate_allowed_word_append T (degreeGateOrderedState e) p (V.take i) (V.drop i)).mp
    (by simpa only [List.take_append_drop] using hV)
  simpa only [degree_gate_oriented_end_sound T e p _ H.1] using H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
