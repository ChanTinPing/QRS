module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostReplayCompletion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_real_word_birth_options (T : Finset Offer) (e : ℕ×ℕ)
    (p : Option Offer) (W : DegreeGateWord)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W) :
    ∀ z ∈ degreeGateRealWordTrace e W, z.2∈degreeGateHostBirthOptions T z.1.1 z.1.2 := by
  induction W generalizing e p with
  | nil => simp [degreeGateRealWordTrace,degreeGateOrientedTrace,degreeGateOrientedWords]
  | cons a W ih =>
    obtain ⟨hA,_,he,hc,hne,hW⟩ := hW
    let b := degreeGateOrientedLabel e a
    let v := degreeGateOrientedNext e b
    have hc' : a.2∈degreeGateFirstChildren (degreeGateOrderedState e) a.1 :=
      mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hc⟩
    have hV : degreeGateOrderedState v=a.2 := degree_gate_oriented_child_sound _ _ he hc'
    intro z hz
    change z∈(e,b.1)::degreeGateRealWordTrace v W at hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact mem_image.mpr ⟨a.1,mem_filter.mpr ⟨hA,he⟩,rfl⟩
    · exact ih v (some a.1) (hV.symm ▸ hW) z hz

theorem degree_gate_merged_reindex_live_birth_options
    (T : Finset Offer) (e : ℕ×ℕ) (p : Option Offer) (V W : DegreeGateWord) (k : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (Z : List ℕ)
    (hZ : ∀ i∈Z, i < (degreeGatePhysicalForkMergedTrace e V W k).length) :
    ∀ z ∈ degreeGateReindexTrace (degreeGatePhysicalForkMergedTrace e V W k) Z,
      z.2∈degreeGateHostBirthOptions T z.1.1 z.1.2 := by
  let F := degreeGatePhysicalForkMergedTrace e V W k
  intro z hz
  obtain ⟨i,hi,heq⟩ := List.mem_map.mp hz
  change (F[i]?).getD ((0,0),0) = z at heq
  have hI : i < F.length := hZ i hi
  have hzF : z ∈ F := by
    rw [List.getElem?_eq_getElem hI] at heq
    exact heq ▸ List.getElem_mem hI
  rcases List.mem_append.mp hzF with hzV|hzW
  · exact degree_gate_real_word_birth_options T e p V hV z hzV
  · exact degree_gate_real_word_birth_options T e p W hW z (List.mem_of_mem_drop hzW)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
