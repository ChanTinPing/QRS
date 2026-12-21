module

public import BookJointSurvivalRows
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- The nonincident comparison keeps its pivot and removes the other
internal faces on the four numeric root labels. -/
def nativeNonincidentMask (full : List Offer) (roots : Finset ℕ) (pivot : Offer) : List Offer := by
  classical
  exact full.filter (fun T=>decide (T=pivot ∨ ¬faceVerts T⊆roots))

theorem native_nonincident_mask_mem (full : List Offer) (roots : Finset ℕ)
    (pivot T : Offer) :
    T∈nativeNonincidentMask full roots pivot ↔
      T∈full ∧ (T=pivot ∨ ¬faceVerts T⊆roots) := by
  classical
  simp [nativeNonincidentMask]

/-- At most four physical triangles are entirely supported on the four
root labels, because each is determined by its three-element vertex set. -/
theorem native_nonincident_mask_removed_card
    (full : List Offer) (roots : Finset ℕ) (pivot : Offer) (hR : roots.card≤4) :
    (full.toFinset \ (nativeNonincidentMask full roots pivot).toFinset).card≤4 := by
  classical
  let B := full.toFinset \ (nativeNonincidentMask full roots pivot).toFinset
  have hM (u : B) : faceVerts u.val∈roots.powersetCard 3 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,faceVerts_card _⟩
    obtain ⟨hFull,hNo⟩ := Finset.mem_sdiff.mp u.property
    by_contra hx
    exact hNo (List.mem_toFinset.mpr ((native_nonincident_mask_mem _ _ _ _).mpr
      ⟨List.mem_toFinset.mp hFull,Or.inr hx⟩))
  let j : B → roots.powersetCard 3 := fun u=>⟨faceVerts u.val,hM u⟩
  have hj : Function.Injective j := by
    intro a b he
    exact Subtype.ext (offer_eq_of_verts_eq (congrArg Subtype.val he))
  have h := Fintype.card_le_of_injective j hj
  rw [Fintype.card_coe,Fintype.card_coe,Finset.card_powersetCard] at h
  exact h.trans ((Nat.choose_le_choose 3 hR).trans_eq (by decide : Nat.choose 4 3=4))

theorem native_nonincident_mask_removed_rows
    (full : List Offer) (roots : Finset ℕ) (pivot : Offer) (hR : roots.card≤4) (e : Edge) :
    (incidence (full.toFinset \ (nativeNonincidentMask full roots pivot).toFinset) e).card≤4 :=
  (Finset.card_filter_le _ _).trans (native_nonincident_mask_removed_card full roots pivot hR)

end
end JSP960.TrueFourCycle
