module

public import TrueFourCycleLongInjectiveFixedFrame
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem longInjective_fixed_frame_native_to_path {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (d a b : ℕ)
    (z : F.Native d a b) (P : List ℕ×List ℕ)
    (hDecode : longInjectiveLocalDecodes a b z.2.val.val.1.val.val (F.geom P)) :
    F.Paths a b P := by
  let T := liveProposals (physicalCompleteOffers N) G
  let q := z.2.val.val
  let p := q.1.val
  let u := F.anchor
  let x := F.leftStart
  let y := F.rightStart
  have hPivot : offShortActualLocalPivot N d a b G p=F.pivot :=
    Subtype.ext z.2.property.1
  have hRoot : p.val.1∈(F.geom P).birth.edges := by
    change p.val.1∈F.birth.val.edges
    rw [z.2.property.1]
    exact F.pivotInBirth
  have hNo : ∀ j,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p)
      (D.map OffNativeTrunkStep.move) j := by
    rw [←z.2.val.property]
    exact q.2.property.2.2
  have hSafe := ((longInjective_compatible_noBad_exact N d a b G p D (F.geom P)
    hDecode hRoot).mp hNo).2.2
  change longInjectiveProtectedArms
    (faceVerts F.birth.val ∪ (longInjectiveBackwardBirths
      (offShortActualLocalPivot N d a b G p) (D.map OffNativeTrunkStep.move)).toFinset)
    P.1 P.2 at hSafe
  rw [hPivot] at hSafe
  have hProtected : longInjectiveProtectedArms F.old P.1 P.2 := hSafe
  have hu : u∈F.old := mem_union_left _ F.anchorInBirth
  have hx : x∈F.old := mem_union_left _ F.leftInBirth
  have hy : y∈F.old := mem_union_left _ F.rightInBirth
  have hBase : faceVerts F.birth.val⊆F.old := fun _ hz=>mem_union_left _ hz
  obtain ⟨A,B,hL,hR,_,_,_,ha,hb,_,hRA,hRB,hSeam⟩ := hDecode
  obtain ⟨hWL,hWR,_,_,_⟩ := longInjective_native_sector_unpack N d _ _ _ G p.val p.property
  have hAllowedL := ((degree_gate_direct_roster_spec T d _ _ _ _).mp hWL).1
  have hAllowedR := ((degree_gate_direct_roster_spec T d _ _ _ _).mp hWR).1
  change p.val.2.1.1=(F.birth.val,edge u x)::A at hL
  change p.val.2.1.2=(F.birth.val,edge u y)::B at hR
  rw [hL] at hAllowedL
  rw [hR] at hAllowedR
  have hStartL := (longInjective_true_child_started N G _ _ u x F.old P.1
    F.birth.property F.leftChild hBase hProtected.2.2.1).1
  have hStartR := (longInjective_true_child_started N G _ _ u y F.old P.2
    F.birth.property F.rightChild hBase hProtected.2.2.2.1).1
  obtain ⟨hWalkL,hSpokeL⟩ := longInjective_actual_arm_to_link_path N G u x P.1 A
    (some F.birth.val) hStartL (fun v hv he=>hProtected.2.2.1 v hv (he.symm ▸ hu))
    (List.nodup_cons.mpr ⟨fun hm=>hProtected.2.2.1 x hm hx,hProtected.1⟩)
    hRA hAllowedL.2.2.2.2.2
  obtain ⟨hWalkR,hSpokeR⟩ := longInjective_actual_arm_to_link_path N G u y P.2 B
    (some F.birth.val) hStartR (fun v hv he=>hProtected.2.2.2.1 v hv (he.symm ▸ hu))
    (List.nodup_cons.mpr ⟨fun hm=>hProtected.2.2.2.1 y hm hy,hProtected.2.1⟩)
    hRB hAllowedR.2.2.2.2.2
  let l := longInjectiveArmEnd x P.1
  let r := longInjectiveArmEnd y P.2
  change faceVerts p.val.2.2={u,l,r} at hSeam
  have hNe : u≠l ∧ u≠r ∧ l≠r := by
    have hCard := faceVerts_card p.val.2.2
    rw [hSeam] at hCard
    refine ⟨?_,?_,?_⟩
    · intro H
      rw [←H] at hCard
      simp only [Finset.insert_idem] at hCard
      have H' := Finset.card_insert_le u ({r}:Finset ℕ)
      simp only [Finset.card_singleton] at H'
      omega
    · intro H
      rw [←H] at hCard
      have H' := Finset.card_insert_le l ({u}:Finset ℕ)
      simp only [Finset.card_singleton] at H'
      have hSet : ({u,l,u}:Finset ℕ)={l,u} := by ext v; simp [or_comm,or_left_comm]
      rw [hSet] at hCard
      omega
    · intro H
      rw [←H, Finset.insert_eq_of_mem (Finset.mem_singleton_self l)] at hCard
      have H' := Finset.card_insert_le u ({l}:Finset ℕ)
      simp only [Finset.card_singleton] at H'
      omega
  have hEdges := JSP960.BookSingleSurvival.AllPairPool.face_edges_three p.val.2.2 u l r
    hNe.1 hNe.2.1.symm hNe.2.2.symm hSeam
  have hRim : edge l r∈p.val.2.2.edges := by
    apply List.mem_toFinset.mp
    change edge l r∈faceEdges p.val.2.2
    rw [hEdges]
    simp
  have hLive : p.val.2.2∈T := q.1.property.2.symm ▸ z.1.property
  exact ⟨ha,hb,hProtected,hSpokeL,hSpokeR,hWalkL,hWalkR,hNe.2.2,
    longInjective_true_offer_edge_live N G _ hLive _ hRim⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
