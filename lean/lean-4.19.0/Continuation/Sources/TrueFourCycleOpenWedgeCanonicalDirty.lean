module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeModerateNative
public import TrueFourCycleOpenWedgeOverflowNative
public import TrueFourCycleOpenWedgeCapacityBridge
@[expose] public section

/-! The genuine cap-complement event, in actual named native
moderate/overflow coordinates. The type of the two tapes comes from
the real roster, not from the geometric augmented host. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeOpenWedgeDirtyByName (n : ℕ) (all : Finset Offer) (g : Graph)
    (T : Offer) (fake : Edge) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (p : Offer) :
    Set (OfferType (seedDisabledCatalog all g T)×Fin 2→ℝ) :=
  (⋃ j : Fin 40,{x | 2≤j.val ∧ x∈nativeOpenWedgeSeedSixModerate n all g T p fake roots t j.val}) ∪
    nativeOpenWedgeSeedSixOverflow n all g T p fake roots t

set_option maxHeartbeats 17000000 in
theorem canonical_open_wedge_dirty_cover
    {n : ℕ} {g : Graph} {a eta : ℝ} (all : Finset Offer) (T : Offer) (fake : Edge)
    (hG : NativeTerminalEndpoint n a all g) (hf : fake.1<fake.2) (hfn : fake.2<n)
    (hT : Eligible (fake::g) T) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (hB : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40))) :
    let os := seedDisabledCatalog all g T
    let q := nativeTerminalDepth n
    let r (j : Fin 3) : Call Unit (fake::g) os (2*q) := openWedgeSeedRoot (2*q) hT (roots j)
    let hi (U : Offer) (hU : U∈os) :=
      eligible_fake_cons_of_real g fake U (seed_disabled_catalog_eligible all g T U hU)
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    ∀ p x,seedSixRaw os q (nativeFin2Tape x) →
      x∉openWedgeRawSmall hi (faceEdges T) (faceVerts T) phys p q r t →
      literalNativeRawSixMark phys p q r t x≠0 →
      nativeFin2Tape x∈nativeOpenWedgeDirtyByName n all g T fake roots t p.val := by
  classical
  intro os q r hi phys p x hRaw hLarge hMark
  let A := nativeOpenWedgeSixHost all T hG fake hf hfn hT roots t p hB
  let R (j : Fin 3) : Call Unit (fake::g) os q := openWedgeSeedRoot q hT (roots j)
  have hCap : q≤2*q := by omega
  have hR : (fun j=>lowerCapacityCall q (r j))=R := by
    funext i
    simp only [r,R,openWedgeSeedRoot,lower_capacity_root]
  have hSmall := literal_open_wedge_small_capacity_invariant hi q hCap
    (faceEdges T) (faceVerts T) phys p q r t
  have hM := literal_native_raw_six_mark_capacity_invariant q hCap phys p q r t x
  rw [hR] at hSmall hM
  have hL : x∉openWedgeRawSmall hi (faceEdges T) (extraSupport (faceEdges T)) phys p q R t := by
    rw [triangleSeed_same_edges,hSmall]
    exact hLarge
  have hE := literal_capped_open_wedge_signed_dirty_cover A rfl R t rfl rfl rfl rfl rfl rfl x
  change _→_→_→_ at hE
  have hp : A.label A.pivot=p := phys.symm_apply_apply p
  have hLabel : A.label.symm=phys := rfl
  simp only [hLabel,hp] at hE
  have h := hE hRaw hL (fun h0=>hMark (hM ▸ h0))
  unfold actualOpenWedgeDirty at h
  rcases h with h|h
  · obtain ⟨j,hj,hM⟩ := mem_iUnion.mp h
    exact Or.inl (mem_iUnion.mpr ⟨j,hj,
      (native_open_wedge_seed_six_moderate_mk hG fake hf hfn hT roots t p hB j.val _).mp hM⟩)
  · exact Or.inr ((native_open_wedge_seed_six_overflow_mk hG fake hf hfn hT roots t p hB _).mp h)

end
end JSP960.TrueFourCycle
