module

public import TrueFourCycleCanonicalSharedCore
@[expose] public section

/-! In the genuine single-extra two-colour lane, the exceptional
part of the canonical read cover is exactly the one possible
cross-colour gate. The other retained types are ordinary on the
actual repair forest, not accidental cross-world aliases. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem admittedExceptionals_eq_oneExtraFaces {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (e : Edge) (hOne : L.extra = {e}) :
    admittedExceptionalTypes L offers = oneExtraFaces L.asEnrollment offers e := by
  classical
  ext T
  unfold admittedExceptionalTypes oneExtraFaces
  simp only [Finset.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hT,hAd,hNo⟩
    obtain ⟨f,hf,hfE⟩ := exceptional_has_extra hAd hNo
    have hf' : f = e := Finset.mem_singleton.mp (hOne ▸ hfE)
    subst f
    refine ⟨hT,hf,?_,hAd.2,hNo⟩
    intro u hu
    obtain ⟨huF,huE⟩ := Finset.mem_sdiff.mp hu
    exact (Finset.mem_union.mp (hAd.1 huF)).resolve_right
      (fun h => huE (hOne ▸ h))
  · rintro ⟨hT,he,hOrd,hEn,hNo⟩
    refine ⟨hT,⟨?_,hEn⟩,hNo⟩
    intro u hu
    by_cases h : u = e
    · apply Finset.mem_union_right
      change u ∈ L.extra
      rw [hOne]
      exact Finset.mem_singleton.mpr h
    · apply Finset.mem_union_left
      exact hOrd (Finset.mem_sdiff.mpr ⟨hu,fun hU => h (Finset.mem_singleton.mp hU)⟩)

theorem genuine_two_colour_shared_roster_card
    {m : ℕ} (L : BirthLog m) (T : Offer)
    (hI : L.initial = faceVerts T) (hS : L.seed = faceEdges T)
    {x y : ℕ} (hxy : x ≠ y) (hOne : L.extra = {edge x y})
    (offers : Finset Offer) (d k j : SeedTag L.seed) (hkj : k ≠ j)
    (hx : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (by rw [hOne])) hI hS d).colour x = some k)
    (hy : let Q := trimBirthLog L (L.resourceRank (edge x y));
           (actualOrdinaryCatalogueColourGeometry Q T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (by rw [hOne])) hI hS d).colour y = some j)
    (M : Finset Edge) (ty : Fin m → Offer) :
    (L.retainedBirthTypes M ty ∪ admittedExceptionalTypes L offers).card ≤
      (L.retainedBirths M).card+1 := by
  have hE : edge x y ∈ L.extra := hOne.symm ▸ Finset.mem_singleton_self _
  have h := actual_two_born_colours_unique_gate_and_passive L T hI hS hxy hE
    (by rw [hOne]) offers d k j hkj hx hy
  rw [admittedExceptionals_eq_oneExtraFaces L offers _ hOne]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le h.1)

end
end JSP960.TrueFourCycle
