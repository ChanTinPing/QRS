module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostWordCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGatePhysicalWordLabels : Edge → DegreeGateWord → List (ℕ × Bool)
  | _, [] => []
  | e, z::W => degreeGatePhysicalWordLabel e z :: degreeGatePhysicalWordLabels z.2 W

@[simp] theorem degree_gate_physical_word_labels_length (W : DegreeGateWord) (e : Edge) :
    (degreeGatePhysicalWordLabels e W).length = W.length := by
  induction W generalizing e with
  | nil => rfl
  | cons z W ih => simp [degreeGatePhysicalWordLabels, ih]

theorem degree_gate_physical_word_labels_append (e : Edge) (V W : DegreeGateWord) :
    degreeGatePhysicalWordLabels e (V++W) =
      degreeGatePhysicalWordLabels e V ++ degreeGatePhysicalWordLabels (degreeGateWordEnd e V) W := by
  induction V generalizing e with
  | nil => rfl
  | cons z V ih =>
    simp only [List.cons_append, degreeGatePhysicalWordLabels, ih]
    rw [show degreeGateWordEnd e (z :: V) = degreeGateWordEnd z.2 V from
      degree_gate_word_end_append e [z] V]

theorem degree_gate_physical_word_labels_injective (T : Finset Offer) (e : Edge)
    (p : Option Offer) (V W : DegreeGateWord)
    (hV : degreeGateAllowedWord T e p V) (hW : degreeGateAllowedWord T e p W)
    (h : degreeGatePhysicalWordLabels e V = degreeGatePhysicalWordLabels e W) : V = W := by
  induction V generalizing e p W with
  | nil =>
    have hL := congrArg List.length h
    simpa using hL.symm
  | cons z V ih =>
    cases W with
    | nil =>
      have hL := congrArg List.length h
      simp at hL
    | cons w W =>
      obtain ⟨_,_,hz,hz₀,hz₁,hV⟩ := hV
      obtain ⟨_,_,hw,hw₀,hw₁,hW⟩ := hW
      change _ :: _ = _ :: _ at h
      obtain ⟨h₁,h₂⟩ := List.cons.inj h
      have hzw : z = w := degree_gate_physical_word_label_step_injective e z w hz hw
        (mem_erase.mpr ⟨hz₁,List.mem_toFinset.mpr hz₀⟩)
        (mem_erase.mpr ⟨hw₁,List.mem_toFinset.mpr hw₀⟩) h₁
      subst w
      exact congrArg (List.cons z) (ih _ _ _ hV hW h₂)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
