module

public import TrueFourCycleActiveIncidenceBudget
public import TrueFourCycleForwardNamedSlots
public import TrueFourCycleTrueForwardRawCap
@[expose] public section

/-! Each physical edge is consumed at most once in each of the two
true worlds. Thus removing an arbitrary fixed subfamily of the marked
accepted types costs at most two candidates per live row, regardless
of the number of paid forward marks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {I : Type*}

theorem true_active_catalogue_incidence_le_two
    (G : Finset Edge × Finset Edge) (raw : List I)
    (mark : I→SharedDeleteMark Edge) (ty : I→Offer)
    (hSame : ∀ i∈raw,(mark i).faces=faceEdges (ty i))
    (ban : Finset Offer)
    (hBan : ∀ T∈ban,∃ i∈activeTaggedDeleteTrace mark G raw,ty i=T)
    (e : Edge) :
    (incidence ban e).card≤2 := by
  classical
  let A := activeTaggedDeleteTrace mark G raw
  let box := A.filter (fun i => decide (e∈(mark i).faces))
  have hSub : incidence ban e ⊆ (box.map ty).toFinset := by
    intro T hT
    obtain ⟨hB,hE⟩ := Finset.mem_filter.mp hT
    obtain ⟨i,hi,rfl⟩ := hBan T hB
    have hRaw := (activeTaggedDeleteTrace_sublist mark G raw).subset hi
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true (hSame i hRaw ▸ hE : e∈(mark i).faces)⟩,rfl⟩)
  have hCt : box.length=(actualActiveDeleteTrace G (raw.map mark)).countP
      (fun T => decide (e∈T.faces)) := by
    rw [←activeTaggedDeleteTrace_map mark G raw,List.countP_map]
    exact List.countP_eq_length_filter.symm
  have hP := active_incidence_count_at_most_live G (raw.map mark) e
  have hLe : livePairMultiplicity G e≤2 := by unfold livePairMultiplicity; split <;> split <;> omega
  exact ((Finset.card_le_card hSub).trans ((List.toFinset_card_le _).trans_eq (List.length_map ty))).trans
    (hCt.symm ▸ hP.trans hLe)

theorem trimmed_forward_active_rows_le_two {m : ℕ} {os : List Offer}
    (key : Fin m ↪ OfferType os)
    (G : Finset Edge × Finset Edge) (raw : List I)
    (mark : I→SharedDeleteMark Edge) (ty : I→Offer)
    (hSame : ∀ i∈raw,(mark i).faces=faceEdges (ty i))
    (hKey : ∀ j,∃ i∈activeTaggedDeleteTrace mark G raw,ty i=(key j).val)
    (e : Edge) :
    (incidence (os.toFinset \ (trimOffers os (forwardNamedBan key)).toFinset) e).card≤2 := by
  apply true_active_catalogue_incidence_le_two G raw mark ty hSame
  intro T hT
  have h := Finset.mem_sdiff.mp hT
  have ht : T∈forwardNamedBan key := by
    by_contra hn
    apply h.2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp h.1,by simp [hn]⟩)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
  exact hKey j

end
end JSP960.TrueFourCycle
