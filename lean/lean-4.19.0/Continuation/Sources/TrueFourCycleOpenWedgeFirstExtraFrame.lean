module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeNoTetra
public import TrueFourCycleOpenWedgeThirdSeedArm
@[expose] public section

/-! Pool-free extraction of a one-extra active link. Length two is
kept; full geometric K4 classification is never applied to its
two enabled faces. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable {L : BirthLog m} {offers : Finset Offer} {a b : SeedTag L.seed}
variable {target T : Offer} {P : Presentation O C g os}

def NativeActualOpenWedgeFrame (E : Enrollment) (T : Offer) (rim : Edge) : Prop :=
  ∃ (v r s : ℕ) (p : SeedAnchoredOneExtraPath E v r s rim),
    faceVerts T={v,r,s} ∧ E.rank v=0 ∧ E.rank r=0 ∧ E.rank s=0 ∧
    p.labels.Nodup ∧ 3≤p.labels.length

theorem NativeActualOpenFrame.open_wedge {E : Enrollment} {T : Offer} {e : Edge}
    (h : NativeActualOpenFrame E T e) : NativeActualOpenWedgeFrame E T e := by
  obtain ⟨v,r,s,p,hT,hv,hr,hs,hn,hL⟩ := h
  exact ⟨v,r,s,p,hT,hv,hr,hs,hn,by omega⟩

def NativeActualOpenWedgeFirstExtraFrame {m : ℕ} (L : BirthLog m) (T : Offer) : Prop :=
  ∃ x y : ℕ, x≠y ∧ ∃ hOne : L.extra={edge x y},
    let Q:=trimBirthLog L (L.resourceRank (edge x y))
    let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
    let A:=BirthLog.ordinaryOnly Q hP
    NativeActualOpenWedgeFrame A.asEnrollment T (edge x y)

set_option maxHeartbeats 17000000 in
theorem ActualTwoSeedPivot.one_born_open_wedge_frame
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    {x y : ℕ} (hxy : x≠y) (hX : edge x y∈L.extra) (hOne : L.extra⊆{edge x y})
    (d k : SeedTag L.seed)
    (hx : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
           (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x=some k)
    (hy : y∈L.initial) :
    let Q:=trimBirthLog L (L.resourceRank (edge x y))
    let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne
    let A:=BirthLog.ordinaryOnly Q hP
    NativeActualOpenWedgeFrame A.asEnrollment T (edge x y) := by
  classical
  intro Q hP A
  have hyK : y∉edgeEnds k.val := by
    intro hh
    have hIso := actual_own_seed_endpoint_extra_keeps_other_seeds_passive
      L T hI hS hxy hX hOne offers d k hx hh
    by_cases ha : a=k
    · exact E.not_isolated_right (hIso b (fun he=>E.distinct (ha.trans he.symm)))
    · exact E.not_isolated_left (hIso a ha)
  obtain ⟨U,hU,_,_,_⟩ := E.exists_registered_one_extra_gate hOne
  obtain ⟨v,r,F,_,hT,hv,hr,_,hY,_,hNonempty⟩ :=
    actual_third_seed_arm_nonempty_without_pool_completion L T hI hS hxy hX hOne offers d k hx hy hyK hU
  let Y : SeedAnchoredRimArm A.asEnrollment v y y := ⟨[],by simp,by simp,rfl⟩
  let F' : SeedAnchoredOneExtraPath A.asEnrollment v r y (edge x y) := ⟨x,y,rfl,F,Y⟩
  have hN : F'.labels.Nodup := by
    unfold F' SeedAnchoredOneExtraPath.labels
    refine List.nodup_append.mpr ⟨F.simple,by simp [Y],?_⟩
    intro w hw hw'
    have he : w=y := by simpa [Y] using hw'
    exact hY (he ▸ hw)
  have hLen : 3≤F'.labels.length := by
    unfold F' SeedAnchoredOneExtraPath.labels
    simp only [Y,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
    omega
  exact ⟨v,r,y,F',hT,hv,hr,A.initRank y hy,hN,hLen⟩

private theorem wedge_frame_from_born_endpoint
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    {x y : ℕ} (hxy : x≠y) (hOne : L.extra={edge x y})
    (d k : SeedTag L.seed)
    (hx : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
           (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)) hI hS d).colour x=some k) :
    NativeActualOpenWedgeFirstExtraFrame L T := by
  let Q:=trimBirthLog L (L.resourceRank (edge x y))
  let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
  let G:=actualOrdinaryCatalogueColourGeometry Q T hP hI hS d
  have hX : edge x y∈L.extra := hOne.symm ▸ Finset.mem_singleton_self _
  refine ⟨x,y,hxy,hOne,?_⟩
  cases hy : G.colour y with
  | none => exact E.one_born_open_wedge_frame hI hS hxy hX (le_of_eq hOne) d k hx ((G.seed_none y).mpr hy)
  | some j => exact (E.both_born_frame hI hS hxy hX (le_of_eq hOne) d k j hx hy).1.open_wedge

private theorem wedge_trim_colour_same_extra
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
theorem ActualTwoSeedPivot.native_open_wedge_first_extra_frame
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    (hSmall : L.extra.card≤1) :
    NativeActualOpenWedgeFirstExtraFrame L T := by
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
  | some k => exact wedge_frame_from_born_endpoint E hI hS hxy hOne a k hx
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
      have hSwap : L.extra={edge y x} := by rwa [←edge_comm x y]
      have hColour :
          let Q':=trimBirthLog L (L.resourceRank (edge y x));
          (actualOrdinaryCatalogueColourGeometry Q' T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hSwap)) hI hS a).colour y=some k := by
        exact (wedge_trim_colour_same_extra L T hI hS a (le_of_eq hOne) (le_of_eq hSwap)
          (edge_comm x y) y).symm.trans hy
      exact wedge_frame_from_born_endpoint E hI hS hxy.symm hSwap a k hColour

end
end JSP960.TrueFourCycle
