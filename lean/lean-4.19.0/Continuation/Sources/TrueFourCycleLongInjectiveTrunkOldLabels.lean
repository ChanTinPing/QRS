module

public import TrueFourCycleLongInjectiveCompatibleDecode
public import TrueFourCycleFreshShortBackwardsActualWord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Backward birth labels depend on the actual pivot resources and
offers, but not on the previously seen set. -/
def longInjectiveBackwardBirths {G : Graph} {T : Finset Offer} :
    CutEdge G→List (OffFreshBackwardMove G T)→List ℕ
  | _,[] => []
  | f,b::W => degreeGateThird f.val b.1.val::longInjectiveBackwardBirths b.2 W

/-- Exact content of the original no-bad-coordinate guard. Both the
within-trunk repeats and intersections with the entire earlier
physical footprint are excluded. -/
theorem longInjective_original_noBad_iff {G : Graph} {T : Finset Offer}
    (f : CutEdge G) (old : Finset ℕ) (W : List (OffFreshBackwardMove G T)) :
    (∀ j,¬offFreshActualBadLabelAt (f,old) W j) ↔
      (longInjectiveBackwardBirths f W).Nodup ∧
        ∀ z∈longInjectiveBackwardBirths f W,z∉old := by
  induction W generalizing f old with
  | nil => simp [offFreshActualBadLabelAt,longInjectiveBackwardBirths]
  | cons b W ih =>
    let z := degreeGateThird f.val b.1.val
    let L := longInjectiveBackwardBirths b.2 W
    change (∀ j,¬offFreshActualBadLabelAt (f,old) (b::W) j) ↔
      (z::L).Nodup ∧ ∀ v∈z::L,v∉old
    constructor
    · intro h
      have hz : z∉old := h 0
      have hRec : ∀ j,¬offFreshActualBadLabelAt (b.2,insert z old) W j :=
        fun j=>h (j+1)
      obtain ⟨hn,hNew⟩ := (ih b.2 (insert z old)).mp hRec
      refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
      · intro hm
        exact hNew z hm (by simp)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact hz
        · exact fun hOld=>hNew v hv (mem_insert_of_mem hOld)
    · rintro ⟨hN,hOld⟩ j
      cases j with
      | zero => exact hOld z (by simp)
      | succ j =>
        have hRec : ∀ v∈L,v∉insert z old := by
          intro v hv hBad
          rcases mem_insert.mp hBad with h|h
          · exact (List.nodup_cons.mp hN).1 (h ▸ hv)
          · exact hOld v (List.mem_cons_of_mem z hv) h
        exact ((ih b.2 (insert z old)).mpr ⟨(List.nodup_cons.mp hN).2,hRec⟩) j

theorem longInjective_noBad_iff_protected_union {G : Graph} {T : Finset Offer}
    (f : CutEdge G) (F : Finset ℕ) (D : List (OffFreshBackwardMove G T)) (as bs : List ℕ)
    (hLocal : longInjectiveProtectedArms F as bs) :
    let P := longInjectiveBackwardBirths f D
    let Old := F∪P.toFinset
    (∀ j,¬offFreshActualBadLabelAt (f,F∪as.toFinset∪bs.toFinset) D j) ↔
      P.Nodup ∧ (∀ z∈P,z∉F) ∧ longInjectiveProtectedArms Old as bs := by
  intro P Old
  rw [longInjective_original_noBad_iff]
  constructor
  · rintro ⟨hN,hNo⟩
    refine ⟨hN,fun z hz hF=>hNo z hz (mem_union_left _ (mem_union_left _ hF)),
      hLocal.1,hLocal.2.1,?_ ,?_ ,hLocal.2.2.2.2⟩
    · intro z hz ho
      rcases mem_union.mp ho with h|h
      · exact hLocal.2.2.1 z hz h
      · exact hNo z (List.mem_toFinset.mp h) (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hz)))
    · intro z hz ho
      rcases mem_union.mp ho with h|h
      · exact hLocal.2.2.2.1 z hz h
      · exact hNo z (List.mem_toFinset.mp h) (mem_union_right _ (List.mem_toFinset.mpr hz))
  · rintro ⟨hn,hF,hProtected⟩
    refine ⟨hn,?_⟩
    intro z hz hBad
    rcases mem_union.mp hBad with h|h
    · rcases mem_union.mp h with h|h
      · exact hF z hz h
      · exact hProtected.2.2.1 z (List.mem_toFinset.mp h) (mem_union_right _ (List.mem_toFinset.mpr hz))
    · exact hProtected.2.2.2.1 z (List.mem_toFinset.mp h) (mem_union_right _ (List.mem_toFinset.mpr hz))

/-- In the literal compatible-sigma projection, its original no-bad
test becomes exactly disjointness from the first face and every
enrolled backward trunk birth. This adapter keeps the raw pivot and
does not omit any earlier label. -/
theorem longInjective_compatible_noBad_exact
    (N d a b : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G)))
    (C : LongInjectiveLocalGeometry)
    (hC : longInjectiveLocalDecodes a b p.val C)
    (hRoot : p.val.1∈C.birth.edges) :
    let f := offShortActualLocalPivot N d a b G p
    let P := longInjectiveBackwardBirths f (D.map OffNativeTrunkStep.move)
    let F := faceVerts C.birth
    let Old := F∪P.toFinset
    (∀ j,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p)
        (D.map OffNativeTrunkStep.move) j) ↔
      P.Nodup ∧ (∀ z∈P,z∉F) ∧
        longInjectiveProtectedArms Old C.leftLabels C.rightLabels := by
  intro f P F Old
  obtain ⟨A,B,hL,hR,hu,hx,hy,_,_,hSafe,hA,hB,_⟩ := hC
  unfold offShortActualLocalStart
  rw [hL,hR,longInjective_actual_local_footprint C.anchor C.leftStart C.rightStart
    C.leftLabels C.rightLabels A B p.val.1 C.birth hRoot hu hx hy hA hB]
  exact longInjective_noBad_iff_protected_union f F (D.map OffNativeTrunkStep.move)
    C.leftLabels C.rightLabels hSafe

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
