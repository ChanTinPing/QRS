module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeRealSeedSides
public import TrueFourCycleOpenWedgeFirstExtraFrame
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

def RealSeedFaces (offers : Finset Offer) (e : Edge) : Prop :=
  ∃ W∈offers,e∈faceEdges W

def NativeActualRealSpokeOpenFrame (E : Enrollment) (T : Offer) (rim : Edge)
    (offers : Finset Offer) : Prop :=
  ∃ (v r s : ℕ) (p : SeedAnchoredOneExtraPath E v r s rim),
    faceVerts T={v,r,s} ∧ E.rank v=0 ∧ E.rank r=0 ∧ E.rank s=0 ∧
    p.labels.Nodup ∧ 3≤p.labels.length ∧ RealSeedFaces offers (edge v r) ∧ RealSeedFaces offers (edge v s)

def NativeActualRealSpokeFirstExtraFrame {m : ℕ} (L : BirthLog m) (T : Offer)
    (offers : Finset Offer) : Prop :=
  ∃ x y : ℕ, x≠y ∧ ∃ hOne : L.extra={edge x y},
    let Q:=trimBirthLog L (L.resourceRank (edge x y))
    let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
    let A:=BirthLog.ordinaryOnly Q hP
    NativeActualRealSpokeOpenFrame A.asEnrollment T (edge x y) offers

private theorem actual_two_seed_left_has_real_spoke
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target) : RealSeedFaces offers a.val := by
  classical
  cases hK : E.k₁ with
  | zero =>
    have h := E.path₁
    rw [hK] at h
    exact (show False from h).elim
  | succ k =>
    cases hw : E.p₁ with
    | nil =>
      have h := E.path₁
      rw [hK,hw] at h
      exact (show False from h).elim
    | cons p ps =>
      have h := E.path₁
      rw [hK,hw] at h
      have hp : p∈P.catalog E.c₁ := h.1
      have hp' : p∈E.p₁++E.p₂ := List.mem_append.mpr (Or.inl (hw.symm ▸ List.mem_cons_self))
      obtain ⟨e,he,hE⟩ := (P.sound E.c₁ p hp).2.2
      rw [E.root₁,Finset.mem_singleton] at he
      exact ⟨P.kind p,(E.admits p hp').1,mem_faceEdges.mpr (he ▸ hE)⟩

set_option maxHeartbeats 17000000 in
theorem ActualTwoSeedPivot.one_born_open_wedge_real_spokes
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    {x y : ℕ} (hxy : x≠y) (hX : edge x y∈L.extra) (hOne : L.extra⊆{edge x y})
    (d k : SeedTag L.seed)
    (hx : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
           (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x=some k)
    (hy : y∈L.initial)
    (hRealBirth : ∀ W : Offer,L.asEnrollment.birthFace W→W∈offers) :
    let Q:=trimBirthLog L (L.resourceRank (edge x y))
    let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne
    let A:=BirthLog.ordinaryOnly Q hP
    NativeActualRealSpokeOpenFrame A.asEnrollment T (edge x y) offers := by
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
  obtain ⟨v,r,F,hUVert,hT,hv,hr,_,hY,_,hNonempty⟩ :=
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
  have hvL : L.rank v=0 := L.initRank v (by rw [hI,hT]; simp)
  have hrL : L.rank r=0 := L.initRank r (by rw [hI,hT]; simp)
  have hLeft : RealSeedFaces offers (edge v r) :=
    nonempty_open_arm_seed_from_physical_birth_pool L offers hRealBirth
      (edge x y) (le_antisymm hOne (Finset.singleton_subset_iff.mpr hX)) hvL hrL F
      (List.length_pos_iff.mp (by omega))
  have hRight : RealSeedFaces offers (edge v y) := by
    refine ⟨U,(Finset.mem_filter.mp hU).1,edge_mem_faceEdges_iff.mpr ⟨?_,?_,?_⟩⟩
    · rw [hUVert]; simp
    · rw [hUVert]; simp
    · intro hvy
      have hCard := faceVerts_card U
      rw [hUVert,hvy] at hCard
      have hC : ({x,y,y}:Finset ℕ).card≤2 := by simpa using
        (Finset.card_le_two : ({x,y}:Finset ℕ).card≤2)
      omega
  exact ⟨v,r,y,F',hT,hv,hr,A.initRank y hy,hN,hLen,hLeft,hRight⟩

private theorem wedge_equal_seed_face_from_three {T : Offer} {v x y : ℕ}
    (hv : v∈faceVerts T) (hx : x∈faceVerts T) (hy : y∈faceVerts T)
    (hvx : v≠x) (hvy : v≠y) (hxy : x≠y) : faceVerts T={v,x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl <;> assumption
  · rw [faceVerts_card]
    simp [hvx,hvy,hxy]

set_option maxHeartbeats 16000000 in
theorem ActualTwoSeedPivot.both_born_open_wedge_real_spokes
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    {x y : ℕ} (hxy : x≠y) (hX : edge x y∈L.extra) (hOne : L.extra⊆{edge x y})
    (d k j : SeedTag L.seed)
    (hx : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
           (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x=some k)
    (hy : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
           (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour y=some j) :
    let Q:=trimBirthLog L (L.resourceRank (edge x y))
    let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne
    let A:=BirthLog.ordinaryOnly Q hP
    NativeActualRealSpokeOpenFrame A.asEnrollment T (edge x y) offers := by
  classical
  intro Q hP A
  have hkj : k≠j := by
    rintro rfl
    have hIso := actual_two_same_born_colour_other_seeds_passive L T hI hS hxy hX hOne offers d k hx hy
    by_cases ha : a=k
    · exact E.not_isolated_right (hIso b (fun he=>E.distinct (ha.trans he.symm)))
    · exact E.not_isolated_left (hIso a ha)
  have hModes := actual_two_born_colours_unique_gate_and_passive L T hI hS hxy hX hOne offers d k j hkj hx hy
  have hActive := E.exact_two_nonisolated_root_labels hModes.2
  have hSeedL : RealSeedFaces offers k.val := by
    rcases hActive with ⟨ha,_⟩|⟨_,hb⟩
    · exact ha ▸ actual_two_seed_left_has_real_spoke E
    · exact hb ▸ actual_two_seed_left_has_real_spoke E.swap
  have hSeedR : RealSeedFaces offers j.val := by
    rcases hActive with ⟨_,hb⟩|⟨ha,_⟩
    · exact hb ▸ actual_two_seed_left_has_real_spoke E.swap
    · exact ha ▸ actual_two_seed_left_has_real_spoke E
  obtain ⟨U,hU,_,_,_⟩ := E.exists_registered_one_extra_gate hOne
  obtain ⟨hUF,hUF'⟩ := oneExtraFace_full_to_trim L offers hxy hU
  obtain ⟨v,hv,hVX,hVY,_,_,_⟩ :=
    actual_cross_extra_has_shared_initial_anchor Q T hP hI hS d hxy hkj hx hy hUF hUF'
  have hvR : A.rank v=0 := A.initRank v hv
  obtain ⟨r,s,F,_,_,hrR,hsR,hrE,hsE,hN,hLen,_⟩ :=
    actual_cross_born_spokes_have_disjoint_two_arms A (ordinaryOnly_extra_empty Q hP) d k j
      hkj hvR hx hy ((edge_comm x v) ▸ hVX) ((edge_comm y v) ▸ hVY)
  have hrF := edge_mem_faceEdges_iff.mp (show edge v r∈faceEdges T from hS ▸ (hrE ▸ k.prop))
  have hsF := edge_mem_faceEdges_iff.mp (show edge v s∈faceEdges T from hS ▸ (hsE ▸ j.prop))
  have hrs : r≠s := by
    rintro rfl
    exact hkj (Subtype.ext (hrE.symm.trans hsE))
  exact ⟨v,r,s,F,wedge_equal_seed_face_from_three hrF.1 hrF.2.1 hsF.2.1 hrF.2.2 hsF.2.2 hrs,
    hvR,hrR,hsR,hN,by omega,hrE.symm ▸ hSeedL,hsE.symm ▸ hSeedR⟩

private theorem wedge_real_frame_from_born_endpoint
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    {x y : ℕ} (hxy : x≠y) (hOne : L.extra={edge x y})
    (d k : SeedTag L.seed)
    (hx : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
           (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)) hI hS d).colour x=some k)
    (hRealBirth : ∀ W : Offer,L.asEnrollment.birthFace W→W∈offers) :
    NativeActualRealSpokeFirstExtraFrame L T offers := by
  let Q:=trimBirthLog L (L.resourceRank (edge x y))
  let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hOne)
  let G:=actualOrdinaryCatalogueColourGeometry Q T hP hI hS d
  have hX : edge x y∈L.extra := hOne.symm ▸ Finset.mem_singleton_self _
  refine ⟨x,y,hxy,hOne,?_⟩
  cases hy : G.colour y with
  | none => exact E.one_born_open_wedge_real_spokes hI hS hxy hX (le_of_eq hOne) d k hx ((G.seed_none y).mpr hy) hRealBirth
  | some j => exact E.both_born_open_wedge_real_spokes hI hS hxy hX (le_of_eq hOne) d k j hx hy

private theorem wedge_real_trim_colour_same_extra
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
theorem ActualTwoSeedPivot.native_open_wedge_first_extra_real_spokes
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    (hSmall : L.extra.card≤1)
    (hRealBirth : ∀ W : Offer,L.asEnrollment.birthFace W→W∈offers) :
    NativeActualRealSpokeFirstExtraFrame L T offers := by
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
  | some k => exact wedge_real_frame_from_born_endpoint E hI hS hxy hOne a k hx hRealBirth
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
      have hSwap : L.extra={edge y x} := by rw [edge_comm y x]; exact hOne
      have hColour :
          let Q':=trimBirthLog L (L.resourceRank (edge y x));
          (actualOrdinaryCatalogueColourGeometry Q' T
            (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ (le_of_eq hSwap)) hI hS a).colour y=some k := by
        exact (wedge_real_trim_colour_same_extra L T hI hS a (le_of_eq hOne) (le_of_eq hSwap)
          (edge_comm x y) y).symm.trans hy
      exact wedge_real_frame_from_born_endpoint E hI hS hxy.symm hSwap a k hColour hRealBirth

end
end JSP960.TrueFourCycle
