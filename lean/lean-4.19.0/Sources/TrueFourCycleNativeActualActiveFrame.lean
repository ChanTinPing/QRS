module

public import TrueFourCycleNativeActualActiveGate
public import TrueFourCycleNativeActualThirdSeedOpenCore
@[expose] public section

/-! A registered cross-colour gate returns the actual root colours
and the canonical open shape. A one-born contact with two gates
instead returns exactly one tetrahedral support. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}
variable {L : BirthLog m} {offers : Finset Offer} {a b : SeedTag L.seed}
variable {target T : Offer} {P : Presentation O C g os}

def NativeActualOpenFrame (E : Enrollment) (T : Offer) (rim : Edge) : Prop :=
  ∃ (v r s : ℕ) (p : SeedAnchoredOneExtraPath E v r s rim),
    faceVerts T={v,r,s} ∧ E.rank v=0 ∧ E.rank r=0 ∧ E.rank s=0 ∧
    p.labels.Nodup ∧ 4≤p.labels.length

def NativeActualTetraFrame (E : Enrollment) (T : Offer) (offers : Finset Offer)
    (x y : ℕ) : Prop :=
  ∃ U V : Offer, U≠V ∧ oneExtraFaces E offers (edge x y)={U,V} ∧
    ∃ z w, z≠w ∧ z≠x ∧ z≠y ∧ w≠x ∧ w≠y ∧
    faceVerts U={x,y,z} ∧ faceVerts V={x,y,w} ∧ faceVerts T={y,z,w} ∧
    edge x z∈E.ordinary ∧ edge x w∈E.ordinary ∧
    edge y z∈E.ordinary ∧ edge y w∈E.ordinary ∧ edge z w∈E.ordinary

private theorem equal_seed_face_from_three {T : Offer} {v x y : ℕ}
    (hv : v∈faceVerts T) (hx : x∈faceVerts T) (hy : y∈faceVerts T)
    (hvx : v≠x) (hvy : v≠y) (hxy : x≠y) : faceVerts T={v,x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl <;> assumption
  · rw [faceVerts_card]
    simp [hvx,hvy,hxy]

private theorem passive_except_one_contradiction
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target) (k : SeedTag L.seed)
    (hIso : ∀ j : SeedTag L.seed,j≠k→passiveBasinIsolated L offers j.val) : False := by
  by_cases ha : a=k
  · exact E.not_isolated_right (hIso b (fun h=>E.distinct (ha.trans h.symm)))
  · exact E.not_isolated_left (hIso a ha)

set_option maxHeartbeats 16000000 in
theorem ActualTwoSeedPivot.both_born_frame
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
    NativeActualOpenFrame A.asEnrollment T (edge x y) ∧ ((a=k ∧ b=j)∨(a=j ∧ b=k)) := by
  classical
  intro Q hP A
  have hkj : k≠j := by
    rintro rfl
    exact passive_except_one_contradiction E k
      (actual_two_same_born_colour_other_seeds_passive L T hI hS hxy hX hOne offers d k hx hy)
  have hModes := actual_two_born_colours_unique_gate_and_passive L T hI hS hxy hX hOne offers d k j hkj hx hy
  refine ⟨?_,E.exact_two_nonisolated_root_labels hModes.2⟩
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
  exact ⟨v,r,s,F,equal_seed_face_from_three hrF.1 hrF.2.1 hsF.2.1 hrF.2.2 hsF.2.2 hrs,
    hvR,hrR,hsR,hN,hLen⟩

set_option maxHeartbeats 18000000 in
theorem ActualTwoSeedPivot.one_born_frame
    (E : ActualTwoSeedPivot (V:=V) P L offers a b target)
    (hI : L.initial=faceVerts T) (hS : L.seed=faceEdges T)
    {x y : ℕ} (hxy : x≠y) (hX : edge x y∈L.extra) (hOne : L.extra⊆{edge x y})
    (d k : SeedTag L.seed)
    (hx : let Q:=trimBirthLog L (L.resourceRank (edge x y));
          (actualOrdinaryCatalogueColourGeometry Q T
           (trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne) hI hS d).colour x=some k)
    (hy : y∈L.initial)
    (hOffers : ∀ W : Offer,faceEdges W⊆L.host→W≠T→W∈offers) :
    let Q:=trimBirthLog L (L.resourceRank (edge x y))
    let hP:=trimBirthLog_pivots_ordinary_at_unique_extra_rank L _ hOne
    let A:=BirthLog.ordinaryOnly Q hP
    NativeActualOpenFrame A.asEnrollment T (edge x y)∨NativeActualTetraFrame L.asEnrollment T offers x y := by
  classical
  intro Q hP A
  have hyK : y∉edgeEnds k.val := by
    intro h
    exact passive_except_one_contradiction E k
      (actual_own_seed_endpoint_extra_keeps_other_seeds_passive L T hI hS hxy hX hOne offers d k hx h)
  obtain ⟨U,hU,_,_,_⟩ := E.exists_registered_one_extra_gate hOne
  by_cases hSecond : ∃ W∈oneExtraFaces L.asEnrollment offers (edge x y),W≠U
  · obtain ⟨W,hW,hWU⟩ := hSecond
    obtain ⟨hEq,hTetra⟩ :=
      actual_two_gates_third_seed_core_tetrahedron L T hI hS hxy hOne offers d k hx hy hyK hWU.symm hU hW
    exact Or.inr ⟨U,W,hWU.symm,hEq,hTetra⟩
  · obtain ⟨v,r,F,_,hT,hv,hr,_,hY,_,hMode⟩ :=
      actual_third_seed_arm_open_or_tetrahedral L T hI hS hxy hX hOne offers d k hx hy hyK hOffers hU
    have hDeep : 2≤F.rest.length := hMode.resolve_right
      (fun ⟨W,hW,hWU,_⟩=>hSecond ⟨W,hW,hWU⟩)
    let Y : SeedAnchoredRimArm A.asEnrollment v y y := ⟨[],by simp,by simp,rfl⟩
    let F' : SeedAnchoredOneExtraPath A.asEnrollment v r y (edge x y) := ⟨x,y,rfl,F,Y⟩
    have hN : F'.labels.Nodup := by
      unfold F' SeedAnchoredOneExtraPath.labels
      refine List.nodup_append'.mpr ⟨F.simple,by simp [Y],?_⟩
      intro w hw hw'
      have he : w=y := by simpa [Y] using hw'
      exact hY (he ▸ hw)
    have hLen : 4≤F'.labels.length := by
      unfold SeedAnchoredOneExtraPath.labels F'
      simp only [Y,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
      omega
    exact Or.inl ⟨v,r,y,F',hT,hv,hr,A.initRank y hy,hN,hLen⟩

end
end JSP960.TrueFourCycle

