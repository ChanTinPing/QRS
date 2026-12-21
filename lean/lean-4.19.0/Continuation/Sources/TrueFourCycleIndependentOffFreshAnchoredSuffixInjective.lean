module

public import TrueFourCycleIndependentOffFreshNativeDecodedCellCount
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkInjectiveCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

private theorem off_fresh_true_bits_of_tops (L : List (ℕ×Bool))
    (h : ∀ z∈L,z.2=true) :
    L=(L.map Prod.fst).map (fun x=>(x,true)) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    have hz : z.2=true := h z List.mem_cons_self
    have hTail : ∀ w∈L,w.2=true := fun w hw=>h w (List.mem_cons_of_mem _ hw)
    have hZ : z=(z.1,true) := Prod.ext rfl hz
    change z::L=(z.1,true)::(L.map Prod.fst).map (fun x=>(x,true))
    exact congrArg₂ List.cons hZ (ih hTail)

/-- Once the entrance focus and its parent's choice are fixed, known
anchor-bit continuation makes actual third labels an injective word
code, not only a code for the final edge. -/
theorem off_fresh_actual_anchored_suffix_injective
    (T : Finset Offer) (e : ℕ×ℕ) (p : Option Offer)
    (V W : DegreeGateWord)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (hBV : ∀ z∈degreeGateOrientedWords e V,z.2=true)
    (hBW : ∀ z∈degreeGateOrientedWords e W,z.2=true)
    (hTops : (degreeGateOrientedWords e V).map Prod.fst=(degreeGateOrientedWords e W).map Prod.fst) :
    V=W := by
  apply degree_gate_oriented_words_injective T e p V W hV hW
  exact (off_fresh_true_bits_of_tops _ hBV).trans
    ((congrArg (List.map (fun x : ℕ=>(x,true))) hTops).trans (off_fresh_true_bits_of_tops _ hBW).symm)

/-- Fixed trunk/entrance port identifies the normalised suffix using
only its third-label readout and the forced anchor choices. The
literal omitted parent is preserved by the prefix decomposition. -/
theorem off_fresh_actual_rooted_word_of_prefix_and_tops
    (T : Finset Offer) (e : ℕ×ℕ) (p : Option Offer) (V W : DegreeGateWord) (k : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (hHead : V.take k=W.take k)
    (hBV : ∀ z∈degreeGateOrientedSuffix e k V,z.2=true)
    (hBW : ∀ z∈degreeGateOrientedSuffix e k W,z.2=true)
    (hTops : (degreeGateOrientedSuffix e k V).map Prod.fst=
      (degreeGateOrientedSuffix e k W).map Prod.fst) :
    V=W := by
  let port := degreeGateOrientedEnd e (V.take k)
  let prior := degreeGateWordLast p (V.take k)
  have hVW : degreeGateAllowedWord T (degreeGateOrderedState port) prior (V.drop k) :=
    (degree_gate_oriented_take_allowed T e p V k hV).2
  have hWW := (degree_gate_oriented_take_allowed T e p W k hW).2
  rw [←hHead] at hWW
  unfold degreeGateOrientedSuffix at hBV hBW hTops
  rw [←hHead] at hBW
  rw [←hHead] at hTops
  have hSuffix := off_fresh_actual_anchored_suffix_injective T port prior (V.drop k) (W.drop k)
    hVW hWW hBV hBW hTops
  rw [←List.take_append_drop k V,←List.take_append_drop k W,hHead,hSuffix]

#print axioms off_fresh_actual_rooted_word_of_prefix_and_tops
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
