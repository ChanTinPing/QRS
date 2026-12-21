module

public import TrueFourCycleLongInjectiveFixedFrameEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- No extra hypothesis on the frame is required for a genuine
nonempty-common-history original record: its own start and word
first steps supply all frame data. -/
theorem longInjective_native_extracts_frame
    (N d a b k : ℕ) (G : Graph) (e : CutEdge G)
    (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G)))
    (τ : CutFace (liveProposals (physicalCompleteOffers N) G))
    (z : LongInjectiveFixedTrunkFibre N d a b k G τ.val e D)
    (hLong : 2≤a+b) :
    ∃ F : LongInjectiveFixedFrame N k G e D,
      ∃ w : F.Native d a b,w.1=τ ∧ HEq w.2.val z := by
  let p := z.val.1.val
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨C,hC,_⟩ := longInjective_actual_local_decode_unique N d a b G p.val
    z.val.1.property.1 hLong
  have hCopy := hC
  obtain ⟨A,B,hL,hR,hu,hx,hy,_,_,_,_,_,_⟩ := hCopy
  obtain ⟨hDL,hDR,_,_,_⟩ := longInjective_native_sector_unpack N d _ _ _ G p.val p.property
  have hWL := ((degree_gate_direct_roster_spec T d _ _ _ _).mp hDL).1
  have hWR := ((degree_gate_direct_roster_spec T d _ _ _ _).mp hDR).1
  rw [hL] at hWL
  rw [hR] at hWR
  have hComplete : p.val.1∈(physicalCompleteGraph N).toFinset := by
    obtain ⟨r,hr,hR⟩ := mem_biUnion.mp p.property
    obtain ⟨j,_,hJ⟩ := mem_image.mp hR
    have hE : r=p.val.1 := congrArg Prod.fst hJ
    exact hE ▸ (mem_filter.mp hr).1
  have hNo := z.val.2.property.2.2
  rw [z.property] at hNo
  have hHistory := (longInjective_compatible_noBad_exact N d a b G p D C hC hWL.2.2.1).mp hNo
  let F : LongInjectiveFixedFrame N k G e D :=
    { pivot := offShortActualLocalPivot N d a b G p
      birth := ⟨C.birth,hWL.1⟩
      anchor := C.anchor
      leftStart := C.leftStart
      rightStart := C.rightStart
      pivotInComplete := hComplete
      pivotInBirth := hWL.2.2.1
      leftChild := mem_erase.mpr ⟨hWL.2.2.2.2.1,List.mem_toFinset.mpr hWL.2.2.2.1⟩
      rightChild := mem_erase.mpr ⟨hWR.2.2.2.2.1,List.mem_toFinset.mpr hWR.2.2.2.1⟩
      anchorInBirth := hu
      leftInBirth := hx
      rightInBirth := hy
      trunkLength := z.property ▸ z.val.2.property.1
      trunkChain := z.property ▸ z.val.2.property.2.1
      trunkNodup := hHistory.1
      trunkAvoidsBirth := hHistory.2.1 }
  let w : F.Native d a b := ⟨τ,⟨z,rfl,⟨(C.leftLabels,C.rightLabels),by
      cases C
      exact hC⟩⟩⟩
  exact ⟨F,w,rfl,HEq.rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
