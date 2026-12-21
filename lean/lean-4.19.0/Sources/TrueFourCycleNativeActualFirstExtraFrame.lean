module

public import TrueFourCycleNativeActualActiveFrame
@[expose] public section

/-! Exhaustive frame extraction from a literal two-root mark with at
most one registered physical extra. The extractor may orient the
unique extra from its born endpoint; both-initial cannot occur. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable {L : BirthLog m} {offers : Finset Offer} {a b : SeedTag L.seed}
variable {target T : Offer} {P : Presentation O C g os}

def NativeActualFirstExtraFrame {m : ℕ} (L : BirthLog m) (T : Offer)
    (offers : Finset Offer) : Prop :=
  ∃ x y : ℕ, x≠y ∧ ∃ hOne : L.extra={edge x y},
    let Q:=trimBirthLog L (L.resourceRank (edge x y))
    let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
    let A:=BirthLog.ordinaryOnly Q hP
    NativeActualOpenFrame A.asEnrollment T (edge x y)∨NativeActualTetraFrame L.asEnrollment T offers x y

private theorem frame_from_born_endpoint
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    {x y : ℕ} (hxy : x≠y) (hOne : L.extra={edge x y})
    (d k : SeedTag L.seed)
    (hx : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
           (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)) hI hS d).colour x=some k)
    (hOffers : ∀ U : Offer,faceEdges U⊆L.host→U≠T→U∈offers) :
    NativeActualFirstExtraFrame L T offers := by
  let Q:=trimBirthLog L (L.resourceRank (edge x y))
  let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
  let G:=actualOrdinaryCatalogueColourGeometry Q T hP hI hS d
  have hX : edge x y∈L.extra := hOne.symm ▸ Finset.mem_singleton_self _
  refine ⟨x,y,hxy,hOne,?_⟩
  cases hy : G.colour y with
  | none => exact E.one_born_frame hI hS hxy hX (le_of_eq hOne) d k hx ((G.seed_none y).mpr hy) hOffers
  | some j => exact .inl (E.both_born_frame hI hS hxy hX (le_of_eq hOne) d k j hx hy).1

private theorem trim_colour_same_extra
    (L : BirthLog m) (T : Offer) (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    (d : SeedTag L.seed) {u v : Edge} (hU : L.extra⊆{u}) (hV : L.extra⊆{v})
    (hEq : u=v) (y : ℕ) :
    (actualOrdinaryCatalogueColourGeometry (trimBirthLog L (L.resourceRank u)) T
      (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hU) hI hS d).colour y =
    (actualOrdinaryCatalogueColourGeometry (trimBirthLog L (L.resourceRank v)) T
      (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hV) hI hS d).colour y := by
  subst v
  rfl

set_option maxHeartbeats 19000000 in
theorem ActualTwoSeedPivot.native_first_extra_frame
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    (hSmall : L.extra.card≤1)
    (hOffers : ∀ U : Offer,faceEdges U⊆L.host→U≠T→U∈offers) :
    NativeActualFirstExtraFrame L T offers := by
  classical
  have hNotEmpty : L.extra≠∅ := by
    intro hEmpty
    apply E.not_isolated_left
    intro U _ hAdm hBirth _ _ _
    obtain ⟨e,_,he⟩ := exceptional_has_extra hAdm hBirth
    change e∈L.extra at he
    rw [hEmpty] at he
    exact Finset.not_mem_empty e he
  have hPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNotEmpty)
  obtain ⟨e,hE⟩ := Finset.card_eq_one.mp (by omega : L.extra.card=1)
  have he := hE.symm ▸ Finset.mem_singleton_self e
  have hCan : e.1<e.2 := L.hostCanonical e (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have hxy : e.1≠e.2 := hCan.ne
  let x:=e.1
  let y:=e.2
  have hKey : edge x y=e := edge_of_le hCan.le
  have hOne : L.extra={edge x y} := by rwa [hKey]
  let Q:=trimBirthLog L (L.resourceRank (edge x y))
  let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
  let G:=actualOrdinaryCatalogueColourGeometry Q T hP hI hS a
  cases hx : G.colour x with
  | some k => exact frame_from_born_endpoint E hI hS hxy hOne a k hx hOffers
  | none =>
    cases hy : G.colour y with
    | none =>
      have hxI : x∈L.initial := (G.seed_none x).mpr hx
      have hyI : y∈L.initial := (G.seed_none y).mpr hy
      have hf : edge x y∈L.seed := by
        rw [hS]
        exact edge_mem_faceEdges_iff.mpr ⟨hI ▸ hxI,hI ▸ hyI,hxy⟩
      exact ((Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ (hKey ▸ hf))).elim
    | some k =>
      have hSwap : L.extra={edge y x} := by rwa [edge_comm y x]
      have hColour :
          let Q':=trimBirthLog L (L.resourceRank (edge y x));
          (actualOrdinaryCatalogueColourGeometry Q' T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hSwap)) hI hS a).colour y=some k := by
        exact (trim_colour_same_extra L T hI hS a (le_of_eq hOne) (le_of_eq hSwap)
          (edge_comm x y) y).symm.trans hy
      exact frame_from_born_endpoint E hI hS hxy.symm hSwap a k hColour hOffers

end
end JSP960.TrueFourCycle

