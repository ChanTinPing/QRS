module

public import TrueFourCycleBirthAttachments
public import TrueFourCycleTimedCore
@[expose] public section

/-! A replay of actual admitted physical types on a declared registered
support is exactly its compiled boundary dynamics plus the separate
private-lane readouts. No clock product is asserted by this theorem. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

abbrev PhysicalBoundary (F : RootedBoundaryForest Edge) := {e : Edge // e ∈ F.core}

def physicalBoundaryLabel (F : RootedBoundaryForest Edge) : PhysicalBoundary F ↪ Edge :=
  ⟨Subtype.val,Subtype.val_injective⟩

def physicalLaneOwner (F : RootedBoundaryForest Edge) (fallback : PhysicalBoundary F)
    (e : Edge) : PhysicalBoundary F :=
  if h : e ∈ F.nodes then ⟨F.nearestCore e,F.nearestCore_mem e h⟩ else fallback

theorem physicalLaneOwner_boundary (F : RootedBoundaryForest Edge) (fallback : PhysicalBoundary F)
    (i : PhysicalBoundary F) : physicalLaneOwner F fallback (physicalBoundaryLabel F i) = i := by
  apply Subtype.ext
  have h := F.coreIn i.property
  simp [physicalLaneOwner,physicalBoundaryLabel,h,F.nearestCore_identity i.property]

def coreFacePositions (F : RootedBoundaryForest Edge) (T : Offer)
    (h : faceEdges T ⊆ F.core) : Finset (PhysicalBoundary F) :=
  (faceEdges T).attach.map ⟨fun (e : {e : Edge // e ∈ faceEdges T}) => ⟨e.val,h e.property⟩,fun _ _ hex =>
    Subtype.ext (congrArg (fun q : PhysicalBoundary F => q.val) hex)⟩

theorem coreFacePositions_labels (F : RootedBoundaryForest Edge) (T : Offer)
    (h : faceEdges T ⊆ F.core) :
    (coreFacePositions F T h).map (physicalBoundaryLabel F) = faceEdges T := by
  ext e
  simp only [coreFacePositions,Finset.mem_map]
  constructor
  · rintro ⟨i,⟨j,_,rfl⟩,rfl⟩
    exact j.property
  · intro he
    exact ⟨⟨e,h he⟩,⟨⟨e,he⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

def registeredPhysicalEvent (F : RootedBoundaryForest Edge) (fallback : PhysicalBoundary F)
    (T : Offer) : SeparatedCoreEvent (PhysicalBoundary F) Edge :=
  if h : faceEdges T ⊆ F.core then .core (coreFacePositions F T h)
  else .branch (physicalLaneOwner F fallback (T.a,T.b)) (faceEdges T)

theorem registeredPhysicalEvent_resources (F : RootedBoundaryForest Edge) (fallback : PhysicalBoundary F)
    (T : Offer) :
    (registeredPhysicalEvent F fallback T).resources (physicalBoundaryLabel F) = faceEdges T := by
  unfold registeredPhysicalEvent
  split
  · exact coreFacePositions_labels F T _
  · rfl

theorem legal_registeredPhysicalEvent {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (fallback : PhysicalBoundary (birthLogBoundaryForest L (L.repairMarks offers)))
    (T : Offer) (hT : T ∈ offers) (hAd : L.asEnrollment.admitted T) :
    let F := birthLogBoundaryForest L (L.repairMarks offers)
    (registeredPhysicalEvent F fallback T).honest (physicalLaneOwner F fallback) := by
  intro F
  unfold registeredPhysicalEvent
  split
  · trivial
  · rename_i hNo
    obtain ⟨i,hi,hOwner⟩ := (admitted_face_core_or_single_lane L offers hT hAd).resolve_left hNo
    change ∀ e ∈ faceEdges T, F.nearestCore e = i at hOwner
    intro e he
    have ha : (T.a,T.b) ∈ faceEdges T := by simp [mem_faceEdges,Offer.edges]
    have hNode (r : Edge) (hr : r ∈ faceEdges T) : r ∈ F.nodes := by
      change r ∈ within L.enrolled L.host
      rw [←L.enrolled_partition]
      exact hAd.1 hr
    apply Subtype.ext
    simp [physicalLaneOwner,hNode e he,hNode _ ha,hOwner e he,hOwner _ ha]

theorem registered_physical_replay_compiled {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (ls : List Offer)
    (hLS : ∀ T ∈ ls, T ∈ offers ∧ L.asEnrollment.admitted T)
    (fallback : PhysicalBoundary (birthLogBoundaryForest L (L.repairMarks offers)))
    (s : SeparatedCoreReplayState (PhysicalBoundary (birthLogBoundaryForest L (L.repairMarks offers))) Edge)
    (hValid : s.Valid
      (physicalLaneOwner (birthLogBoundaryForest L (L.repairMarks offers)) fallback)
      (physicalBoundaryLabel (birthLogBoundaryForest L (L.repairMarks offers))))
    (i : PhysicalBoundary (birthLogBoundaryForest L (L.repairMarks offers))) :
    let F := birthLogBoundaryForest L (L.repairMarks offers)
    let xs := ls.map (registeredPhysicalEvent F fallback)
    let r := physicalBoundaryLabel F
    r i ∈ effectiveCoreRun faceEdges (fun _ => true) s.actual ls ↔
      i ∈ effectiveCoreRun Prod.fst Prod.snd (aliveCore s)
        (compileSeparatedCore r s.privateLane xs) ∧
      r i ∈ (xs.foldl (separatedReplayStep r) s).privateLane := by
  intro F xs r
  have hs : ∀ e ∈ xs, e.honest (physicalLaneOwner F fallback) := by
    intro e he
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp he
    exact legal_registeredPhysicalEvent L offers fallback T (hLS T hT).1 (hLS T hT).2
  have hEq : effectiveCoreRun (SeparatedCoreEvent.resources r) (fun _ => true) s.actual xs =
      effectiveCoreRun faceEdges (fun _ => true) s.actual ls := by
    simp only [effectiveCoreRun,xs,List.foldl_map]
    apply congrArg (fun f => List.foldl f s.actual ls)
    funext P T
    simp only [Function.comp_apply,effectiveCoreJump,r,registeredPhysicalEvent_resources]
  rw [←hEq]
  exact separated_core_true_boundary _ _ (physicalLaneOwner_boundary F fallback) xs hs s hValid i

end
end JSP960.TrueFourCycle
