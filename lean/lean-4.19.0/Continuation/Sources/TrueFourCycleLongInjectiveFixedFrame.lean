module

public import TrueFourCycleLongInjectivePhysicalPathReadout
public import TrueFourCycleLongInjectiveNativeMiddleCell
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Fix the literal accepted graph, reverse trunk, last actual birth,
and ordered child choices. No count of possible frames is used here. -/
structure LongInjectiveFixedFrame (N k : ℕ) (G : Graph) (e : CutEdge G)
    (D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))) where
  pivot : CutEdge G
  birth : CutFace (liveProposals (physicalCompleteOffers N) G)
  anchor : ℕ
  leftStart : ℕ
  rightStart : ℕ
  pivotInComplete : pivot.val∈(physicalCompleteGraph N).toFinset
  pivotInBirth : pivot.val∈birth.val.edges
  leftChild : edge anchor leftStart∈degreeGateFirstChildren pivot.val birth.val
  rightChild : edge anchor rightStart∈degreeGateFirstChildren pivot.val birth.val
  anchorInBirth : anchor∈faceVerts birth.val
  leftInBirth : leftStart∈faceVerts birth.val
  rightInBirth : rightStart∈faceVerts birth.val
  trunkLength : D.length=k
  trunkChain : offNativeTrunkChain (fun _ ht=>(mem_filter.mp ht).2) pivot D e
  trunkNodup : (longInjectiveBackwardBirths pivot (D.map OffNativeTrunkStep.move)).Nodup
  trunkAvoidsBirth : ∀ z∈longInjectiveBackwardBirths pivot (D.map OffNativeTrunkStep.move),
    z∉faceVerts birth.val

def LongInjectiveFixedFrame.old {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) : Finset ℕ :=
  faceVerts F.birth.val ∪ (longInjectiveBackwardBirths F.pivot (D.map OffNativeTrunkStep.move)).toFinset

def LongInjectiveFixedFrame.Paths {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (a b : ℕ) (P : List ℕ×List ℕ) : Prop :=
  P.1.length=a ∧ P.2.length=b ∧ longInjectiveProtectedArms F.old P.1 P.2 ∧
  (∀ z∈F.leftStart::P.1,z<N ∧ z≠F.anchor ∧ edge F.anchor z∈G) ∧
  (∀ z∈F.rightStart::P.2,z<N ∧ z≠F.anchor ∧ edge F.anchor z∈G) ∧
  longInjectiveLinkWalk G F.leftStart P.1 ∧ longInjectiveLinkWalk G F.rightStart P.2 ∧
  longInjectiveArmEnd F.leftStart P.1≠longInjectiveArmEnd F.rightStart P.2 ∧
  edge (longInjectiveArmEnd F.leftStart P.1) (longInjectiveArmEnd F.rightStart P.2)∈G

def LongInjectiveFixedFrame.geom {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (P : List ℕ×List ℕ) : LongInjectiveLocalGeometry :=
  ⟨F.birth.val,F.anchor,F.leftStart,F.rightStart,P.1,P.2⟩

def LongInjectiveFixedFrame.Native {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (d a b : ℕ) :=
  Σ τ : CutFace (liveProposals (physicalCompleteOffers N) G),
    {z : LongInjectiveFixedTrunkFibre N d a b k G τ.val e D //
      z.val.1.val.val.1=F.pivot.val ∧
      ∃ P : List ℕ×List ℕ,longInjectiveLocalDecodes a b z.val.1.val.val (F.geom P)}

/-- Explicit old-free genuine link paths give original compatible
sigma records, after choosing the unique true seam type. Both start
resources and the literal existing trunk are kept. -/
theorem longInjective_fixed_frame_path_to_native {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (d a b : ℕ)
    (hLong : 2≤a+b) (hD₁ : a+1<d) (hD₂ : b+1<d)
    (P : List ℕ×List ℕ) (hP : F.Paths a b P) :
    ∃ z : F.Native d a b,longInjectiveLocalDecodes a b z.2.val.val.1.val.val (F.geom P) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let u := F.anchor
  let x := F.leftStart
  let y := F.rightStart
  let t := F.birth.val
  let p := some t
  obtain ⟨ha,hb,hSafe,hA,hB,hWA,hWB,hEnds,hEdge⟩ := hP
  have hu := longInjective_true_offer_vertex_bound N G t F.birth.property u F.anchorInBirth
  have hx : x∈F.old := mem_union_left _ F.leftInBirth
  have hy : y∈F.old := mem_union_left _ F.rightInBirth
  have hOld : faceVerts t⊆F.old := Finset.subset_union_left
  obtain ⟨_,hParA,hOldA⟩ := longInjective_true_child_started N G F.pivot.val t u x F.old P.1
    F.birth.property F.leftChild hOld hSafe.2.2.1
  obtain ⟨_,hParB,hOldB⟩ := longInjective_true_child_started N G F.pivot.val t u y F.old P.2
    F.birth.property F.rightChild hOld hSafe.2.2.2.1
  obtain ⟨⟨τ,A,B⟩,⟨hT,hClose,hRA,hRB,hRawA,hRawB⟩,_⟩ :=
    longInjective_physical_two_arm_ordered N G u hu x y P.1 P.2 p p F.old hx hy
      hA hB hWA hWB hParA hParB hSafe hEnds hEdge
  have hLA : P.1.length<d-1 := by omega
  have hLB : P.2.length<d-1 := by omega
  have hLength : 2≤P.1.length+P.2.length := by simpa [ha,hb] using hLong
  obtain ⟨hMarkA,hMarkB⟩ := longInjective_actual_two_closing_marks N G u x y P.1 P.2
    F.old p p (d-1) τ A B hx hy (fun z hz=>(hA z hz).2.1)
    (fun z hz=>(hB z hz).2.1) hSafe hLength hOldA hOldB hRA hRB hLA hLB hEnds
    hT hClose hRawA hRawB
  have hSafeLocal : longInjectiveProtectedArms (faceVerts t) P.1 P.2 :=
    ⟨hSafe.1,hSafe.2.1,fun v hv h=>hSafe.2.2.1 v hv (hOld h),
      fun v hv h=>hSafe.2.2.2.1 v hv (hOld h),hSafe.2.2.2.2⟩
  let z : DegreeGateHostMarkedObject := (F.pivot.val,((t,edge u x)::A,(t,edge u y)::B),τ)
  have hZ : z∈offShortCleanLocalPorts N d a b G := by
    rw [←ha,←hb]
    exact longInjective_path_yields_actual_clean_port N d G F.pivot.val u x y P.1 P.2 A B t τ
      (faceVerts t) (mem_filter.mpr ⟨F.pivotInComplete,List.mem_toFinset.mp F.pivot.property⟩)
      F.birth.property F.pivotInBirth F.leftChild F.rightChild F.anchorInBirth
      F.leftInBirth F.rightInBirth Finset.Subset.rfl (fun v hv=>(hA v hv).2.1)
      (fun v hv=>(hB v hv).2.1) hSafeLocal hLength hRA hRB hClose hMarkA hMarkB
  let pp : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G := ⟨z,(mem_filter.mp hZ).1⟩
  have hDecode : longInjectiveLocalDecodes a b pp.val (F.geom P) :=
    ⟨A,B,rfl,rfl,F.anchorInBirth,F.leftInBirth,F.rightInBirth,ha,hb,hSafeLocal,hRA,hRB,hClose⟩
  have hPivot : offShortActualLocalPivot N d a b G pp=F.pivot := Subtype.ext rfl
  have hNo : ∀ j,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G pp)
      (D.map OffNativeTrunkStep.move) j := by
    apply (longInjective_compatible_noBad_exact N d a b G pp D _ hDecode F.pivotInBirth).mpr
    rw [hPivot]
    exact ⟨F.trunkNodup,F.trunkAvoidsBirth,hSafe⟩
  let native : OffShortNativeCompatibleSigma N d a b k G τ e :=
    ⟨⟨pp,hZ,rfl⟩,⟨D,F.trunkLength,hPivot.symm ▸ F.trunkChain,hNo⟩⟩
  exact ⟨⟨⟨τ,hT⟩,⟨⟨native,rfl⟩,rfl,⟨P,hDecode⟩⟩⟩,hDecode⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
