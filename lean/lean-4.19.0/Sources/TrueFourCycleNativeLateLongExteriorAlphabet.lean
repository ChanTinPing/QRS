module

public import TrueFourCycleNativeLateTetraExteriorDecode
@[expose] public section

/-! The exterior cut certificate needs one seed tag, one of at
most 20 previous marked endpoints (or none), and one Boolean
for the empty-word seam. For a long cone this costs 42 times
its seed size, not another ambient vertex choice. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer}

abbrev longExteriorAlphabet (seed : Finset Edge) := ↑seed × Fin 21 × Bool

theorem long_exterior_alphabet_card (seed : Finset Edge) :
    Fintype.card (longExteriorAlphabet seed)=42*seed.card := by
  simp [longExteriorAlphabet,Fintype.card_prod,Nat.mul_comm,Nat.mul_left_comm]

def longFixedExteriorData (seed : Finset Edge)
    (ban : Finset Offer) (F : LabelledPlane PhysicalShapeNode) (M : Finset Edge)
    (j : longExteriorAlphabet seed) :
    Option (HostEdge g×Option Edge×List (OfferType (trimOffers os ban))×ℕ) := do
  let e ← if h : j.1.val∈g.toFinset then some (⟨j.1.val,h⟩ : HostEdge g) else none
  let z := optionalTetraMark M j.2.1
  let v ← decodedExteriorOldPrefix (os:=os) seed ban F.visibleBirthList.toFinset M z
  pure (e,z,v,tetraExteriorReadLength v.length j.2.2)

theorem actual_long_exterior_seam_has_fixed_decoded_data
    (seed : Finset Edge) (ban : Finset Offer)
    (F : LabelledPlane PhysicalShapeNode) (M : Finset Edge) (hM : M.card≤20)
    (e : HostEdge g) (hE : e.val∈seed)
    (z : Option Edge) (hz : z.toList.toFinset⊆M)
    (w : List (OfferType (trimOffers os ban))) (l : ℕ) (hL : l≤w.length)
    (hV : decodedExteriorOldPrefix seed ban F.visibleBirthList.toFinset M z=some (w.take (l-1))) :
    ∃ j : longExteriorAlphabet seed,
      longFixedExteriorData seed ban F M j=some (e,z,w.take (l-1),l) := by
  classical
  obtain ⟨k,hk⟩ := optional_tetra_mark_surjective_on_roster M hM z hz
  let j : longExteriorAlphabet seed := (⟨e.val,hE⟩,k,decide (l=1))
  have hLen : tetraExteriorReadLength (w.take (l-1)).length j.2.2=l := by
    have hL' : l-1≤w.length := by omega
    rw [List.length_take,min_eq_left hL']
    rcases Nat.lt_or_ge l 2 with h|h
    · have h01 : l=0∨l=1 := by omega
      rcases h01 with rfl|rfl <;> rfl
    · have hN : l-1≠0 := by omega
      simp [tetraExteriorReadLength,hN]
      omega
  refine ⟨j,?_⟩
  unfold longFixedExteriorData
  rw [dif_pos (show j.1.val∈g.toFinset from e.property)]
  change (decodedExteriorOldPrefix seed ban F.visibleBirthList.toFinset M (optionalTetraMark M k)).bind
    (fun v=>some (e,optionalTetraMark M k,v,tetraExteriorReadLength v.length j.2.2))=_
  rw [hk,hV]
  change some (e,z,w.take (l-1),tetraExteriorReadLength (w.take (l-1)).length j.2.2)=_
  rw [hLen]

end
end JSP960.TrueFourCycle

