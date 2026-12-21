module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostWordList
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_allowed_word_append (T : Finset Offer) (e : Edge) (p : Option Offer)
    (A B : DegreeGateWord) :
    degreeGateAllowedWord T e p (A++B) ↔
      degreeGateAllowedWord T e p A ∧
      degreeGateAllowedWord T (degreeGateWordEnd e A) (degreeGateWordLast p A) B := by
  induction A generalizing e p with
  | nil => simp [degreeGateAllowedWord,degreeGateWordEnd,degreeGateWordLast]
  | cons z A ih =>
    obtain ⟨t,x⟩ := z
    have hE : degreeGateWordEnd e ((t,x)::A) = degreeGateWordEnd x A :=
      degree_gate_word_end_append e [(t,x)] A
    have hP : degreeGateWordLast p ((t,x)::A) = degreeGateWordLast (some t) A :=
      degree_gate_word_last_append p [(t,x)] A
    simp only [List.cons_append, degreeGateAllowedWord, hE, hP, ih]
    tauto

def degreeGateForkHostSuffix (e : Edge) (k : ℕ) (V : DegreeGateWord) :=
  degreeGatePhysicalWordLabels (degreeGateWordEnd e (V.take k)) (V.drop k)

def degreeGateForkHostLastBit (e : Edge) (i : ℕ) (V : DegreeGateWord) : Bool :=
  (degreeGatePhysicalWordLabels e V)[i]?.map Prod.snd |>.getD false

theorem degree_gate_fork_host_labels_length (e : Edge) (k : ℕ) (V W : DegreeGateWord) :
    (degreeGatePhysicalWordLabels e V).length + (degreeGateForkHostSuffix e k W).length =
      V.length + (W.length-k) := by simp [degreeGateForkHostSuffix]

theorem degree_gate_fork_host_lastbit_eq (e : Edge) (i : ℕ) (V : DegreeGateWord)
    (hV : i<V.length) :
    degreeGateForkHostLastBit e i V =
      (degreeGatePhysicalWordLabel (degreeGateWordEnd e (V.take i)) V[i]).2 := by
  have h := degreeGatePhysicalWordLabels e V
  unfold degreeGateForkHostLastBit
  conv_lhs => rw [←List.take_append_drop i V,degree_gate_physical_word_labels_append,
    List.drop_eq_getElem_cons hV, degreeGatePhysicalWordLabels]
  have hL : (degreeGatePhysicalWordLabels e (V.take i)).length = i := by simp [Nat.min_eq_left hV.le]
  simp [List.getElem?_append_right, hL]

theorem degree_gate_fork_host_right_injective (T : Finset Offer) (e : Edge)
    (p : Option Offer) (A V W : DegreeGateWord) (k : ℕ)
    (hV : degreeGateAllowedWord T e p V) (hW : degreeGateAllowedWord T e p W)
    (hAV : ∀ i<k, DegreeGateSharedIndex A V i)
    (hAW : ∀ i<k, DegreeGateSharedIndex A W i)
    (hBit : degreeGateForkHostLastBit e (k-1) V = degreeGateForkHostLastBit e (k-1) W)
    (hSuffix : degreeGateForkHostSuffix e k V = degreeGateForkHostSuffix e k W) : V = W := by
  cases k with
  | zero =>
    exact degree_gate_physical_word_labels_injective T e p V W hV hW
      (by simpa [degreeGateForkHostSuffix,degreeGateWordEnd] using hSuffix)
  | succ i =>
    obtain ⟨_,hvi,hav⟩ := hAV i (Nat.lt_succ_self _)
    obtain ⟨_,hwi,haw⟩ := hAW i (Nat.lt_succ_self _)
    have hVW : degreeGateAncestorAt V ⟨i,hvi⟩ = degreeGateAncestorAt W ⟨i,hwi⟩ :=
      hav.symm.trans haw
    have hPre : V.take i = W.take i := congrArg Prod.fst hVW
    have hT : V[i].1 = W[i].1 := congrArg Prod.snd hVW
    have hSpec (X : DegreeGateWord) (hX : degreeGateAllowedWord T e p X) (hi : i<X.length) :
        degreeGateWordEnd e (X.take i) ∈ X[i].1.edges ∧
          X[i].2 ∈ degreeGateFirstChildren (degreeGateWordEnd e (X.take i)) X[i].1 := by
      have hD := (degree_gate_allowed_word_append T e p (X.take i) (X.drop i)).mp
        (by simpa only [List.take_append_drop] using hX)
      rw [List.drop_eq_getElem_cons hi] at hD
      obtain ⟨_,_,he,hx,hn,_⟩ := hD.2
      exact ⟨he,mem_erase.mpr ⟨hn,List.mem_toFinset.mpr hx⟩⟩
    have hsV := hSpec V hV hvi
    have hsW := hSpec W hW hwi
    rw [←hPre] at hsW
    have hBit' : degreeGateForkHostLastBit e i V = degreeGateForkHostLastBit e i W := hBit
    rw [degree_gate_fork_host_lastbit_eq e i V hvi,
      degree_gate_fork_host_lastbit_eq e i W hwi, ←hPre] at hBit'
    have hLabel : degreeGatePhysicalWordLabel (degreeGateWordEnd e (V.take i)) V[i] =
      degreeGatePhysicalWordLabel (degreeGateWordEnd e (V.take i)) W[i] := by
      apply Prod.ext _ hBit'
      exact congrArg (degreeGateThird (degreeGateWordEnd e (V.take i))) hT
    have hStep := degree_gate_physical_word_label_step_injective _ _ _
      hsV.1 hsW.1 hsV.2 hsW.2 hLabel
    have hTk : V.take (i+1) = W.take (i+1) := by
      rw [List.take_succ_eq_append_getElem hvi,List.take_succ_eq_append_getElem hwi,hPre,hStep]
    have hD₁ := (degree_gate_allowed_word_append T e p (V.take (i+1)) (V.drop (i+1))).mp
      (by simpa only [List.take_append_drop] using hV)
    have hD₂ := (degree_gate_allowed_word_append T e p (W.take (i+1)) (W.drop (i+1))).mp
      (by simpa only [List.take_append_drop] using hW)
    rw [←hTk] at hD₂
    have hDrop : V.drop (i+1) = W.drop (i+1) := by
      apply degree_gate_physical_word_labels_injective T _ _ _ _ hD₁.2 hD₂.2
      unfold degreeGateForkHostSuffix at hSuffix
      rw [←hTk] at hSuffix
      exact hSuffix
    rw [←List.take_append_drop (i+1) V, ←List.take_append_drop (i+1) W, hTk, hDrop]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
