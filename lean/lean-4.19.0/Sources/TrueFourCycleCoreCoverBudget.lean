module

public import TrueFourCycleOwnedNoConflict
public import BookJointSurvivalRows
@[expose] public section

/-! A canonical deterministic cover of all potential shared physical
clock types of a specified retained resource core. Its per-incidence
bound counts one partner core resource, not all pairs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.Catalog
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def retainedSharedTypeCover (core : Finset Edge) (offers : Finset Offer) : Finset Offer :=
  offers.filter (fun T => enabled core T = false)

theorem shared_pair_in_retained_cover (core : Finset Edge) (offers : Finset Offer)
    {T : Offer} (hT : T ∈ offers) {e f : Edge} (he : e ∈ faceEdges T) (hf : f ∈ faceEdges T)
    (hKe : e ∈ core) (hKf : f ∈ core) (hn : e ≠ f) :
    T ∈ retainedSharedTypeCover core offers := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨hT,?_⟩
  have hcard : 1 < (faceEdges T ∩ core).card :=
    Finset.one_lt_card.mpr ⟨e,Finset.mem_inter.mpr ⟨he,hKe⟩,
      f,Finset.mem_inter.mpr ⟨hf,hKf⟩,hn⟩
  simp [enabled,show ¬(faceEdges T ∩ core).card < 2 by omega]

theorem retainedSharedTypeCover_card (core : Finset Edge) (offers : Finset Offer) :
    (retainedSharedTypeCover core offers).card ≤ core.card ^ 2 := by
  unfold retainedSharedTypeCover
  exact disable_card_le_square core offers

theorem retainedSharedTypeCover_incidence_card (core : Finset Edge) (offers : Finset Offer) (e : Edge) :
    (incidence (retainedSharedTypeCover core offers) e).card ≤ core.card := by
  classical
  let C := incidence (retainedSharedTypeCover core offers) e
  have choosePartner (T : Offer) (hT : T ∈ C) :
      ∃ f, f ∈ core ∧ f ∈ faceEdges T ∧ f ≠ e := by
    have hm := Finset.mem_filter.mp hT
    have hC := (Finset.mem_filter.mp hm.1).2
    have hcard : 1 < (faceEdges T ∩ core).card := by
      unfold enabled at hC
      by_contra! h
      simp [show (faceEdges T ∩ core).card < 2 by omega] at hC
    obtain ⟨x,hx,y,hy,hNe⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨hxT,hxK⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyT,hyK⟩ := Finset.mem_inter.mp hy
    by_cases heq : x = e
    · exact ⟨y,hyK,hyT,heq ▸ hNe.symm⟩
    · exact ⟨x,hxK,hxT,heq⟩
  choose f hK hFace hNe using choosePartner
  let sel (T : Offer) := if h : T ∈ C then f T h else e
  apply Finset.card_le_card_of_injOn (s:=C) (t:=core) sel
  · intro T hT
    change T ∈ C at hT
    change sel T ∈ core
    simpa only [sel,dite_eq_left hT] using hK T hT
  · intro U hU V hV hEq
    change U ∈ C at hU
    change V ∈ C at hV
    have heq : f U hU = f V hV := by simpa only [sel,dite_eq_left hU,dite_eq_left hV] using hEq
    exact offer_eq_of_two_edges (hNe U hU).symm (Finset.mem_filter.mp hU).2
      (hFace U hU) (Finset.mem_filter.mp hV).2 (heq.symm ▸ hFace V hV)

end
end JSP960.TrueFourCycle

