module

public import TrueFourCycleNativeLateTetraExteriorAlphabet
@[expose] public section

/-! Read the finite auxiliary label against an actual prefix.
All semantic data used before the uninspected suffix are decoded
from the chart plus its 252-way auxiliary choice. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ}

def tetraDecodedTag (seed : Finset Edge) (hSix : seed.card=6)
    (j : tetraExteriorAlphabet) : Option (HostEdge g) :=
  let e := tetraSeedIndex seed hSix j.1
  if hE : e.val∈g.toFinset then some ⟨e.val,hE⟩ else none

def tetraFixedExteriorData (seed : Finset Edge) (hSix : seed.card=6)
    (ban : Finset Offer) (F : LabelledPlane PhysicalShapeNode) (M : Finset Edge)
    (j : tetraExteriorAlphabet) :
    Option (HostEdge g×Option Edge×List (OfferType (trimOffers os ban))×ℕ) := do
  let e ← tetraDecodedTag seed hSix j
  let z := optionalTetraMark M j.2.1
  let v ← decodedExteriorOldPrefix (os:=os) seed ban F.visibleBirthList.toFinset M z
  pure (e,z,v,tetraExteriorReadLength v.length j.2.2)

theorem actual_tetra_exterior_seam_has_fixed_decoded_data
    (seed : Finset Edge) (hSix : seed.card=6) (ban : Finset Offer)
    (F : LabelledPlane PhysicalShapeNode) (M : Finset Edge) (hM : M.card≤20)
    (e : HostEdge g) (hE : e.val∈seed)
    (z : Option Edge) (hz : z.toList.toFinset⊆M)
    (w : List (OfferType (trimOffers os ban))) (l : ℕ) (hL : l≤w.length)
    (hV : decodedExteriorOldPrefix seed ban F.visibleBirthList.toFinset M z=some (w.take (l-1))) :
    ∃ j : tetraExteriorAlphabet,
      tetraFixedExteriorData seed hSix ban F M j=some (e,z,w.take (l-1),l) := by
  obtain ⟨j,hT,hZ,hLen⟩ := fixed_outer_alphabet_recovers_actual_seam seed hSix M hM e.val hE z hz l w.length hL
  have hDec : tetraDecodedTag (g:=g) seed hSix j=some e := by
    unfold tetraDecodedTag
    have hP : (tetraSeedIndex seed hSix j.1).val∈g.toFinset := hT.symm ▸ e.property
    rw [dite_eq_left hP]
    exact congrArg some (Subtype.ext hT)
  refine ⟨j,?_⟩
  unfold tetraFixedExteriorData
  rw [hDec]
  change (decodedExteriorOldPrefix seed ban F.visibleBirthList.toFinset M (optionalTetraMark M j.2.1)).bind
    (fun v=>some (e,optionalTetraMark M j.2.1,v,tetraExteriorReadLength v.length j.2.2))=_
  rw [hZ,hV]
  change some (e,z,w.take (l-1),tetraExteriorReadLength (w.take (l-1)).length j.2.2) =
    some (e,z,w.take (l-1),l)
  rw [List.length_take,hLen]

theorem actual_tetra_code_uses_only_two_mark_budgets
    (z : Option Edge) :
    2*2+15+z.toList.length=19+z.isSome.toNat := by cases z <;> rfl

end
end JSP960.TrueFourCycle
