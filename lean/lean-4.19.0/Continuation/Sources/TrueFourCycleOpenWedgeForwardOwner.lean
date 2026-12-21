module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeFirstExtraRealSpokes
public import TrueFourCycleOpenWedgeIndexedEnds
public import TrueFourCycleOpenWedgeOwnerHull
public import TrueFourCycleNativeConeReverseLabels
@[expose] public section

/-! The actual forward one-extra witness chooses exactly one
oriented open owner; the missing side pins the common anchor. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 18000000 in
theorem real_spoke_first_extra_frame_has_open_wedge_owner
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {T : Offer} {full : List (Action C O)}
    (h : Chronology P (faceVerts T) full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (v r s : ℕ) (_hvR : v≠r) (_hvS : v≠s) (hrS : r≠s)
    (hT : faceVerts T={v,r,s})
    (hNo : ∀ W∈os,edge r s∉faceEdges W)
    (hFrame : NativeActualRealSpokeFirstExtraFrame (h.birthLog P hHost hCanon hSeed) T os.toFinset) :
    ∃ F : OpenWedgeChartCore,OpenWedgeChartCore.owns T v (edge v r) (edge r s) P full F := by
  classical
  obtain ⟨x,y,_,hOne,w,a,b,F,hVerts,_,_,_,hN,hLen,hPa,hPb⟩ := hFrame
  obtain ⟨J,xs,hJ,hv,h₁,h₂,hEdges,hInd,hKnown,_,hClean⟩ :=
    genuine_open_wedge_path_realizes_indexed_cone_with_ends P hHost h hCanon hSeed
      (edge x y) hOne w a b hVerts F hN hLen
  have hYa : ∃ W∈os,coneSpoke w xs 0∈faceEdges W := by
    obtain ⟨W,hW,he⟩ := hPa
    exact ⟨W,List.mem_toFinset.mp hW,by simpa only [coneSpoke,h₁] using he⟩
  have hYb : ∃ W∈os,coneSpoke w xs (Fin.last J)∈faceEdges W := by
    obtain ⟨W,hW,he⟩ := hPb
    exact ⟨W,List.mem_toFinset.mp hW,by simpa only [coneSpoke,h₂] using he⟩
  have hRSE : edge r s∈faceEdges T :=
    edge_mem_faceEdges_iff.mpr ⟨by rw [hT]; simp,by rw [hT]; simp,hrS⟩
  have hFake := missing_seed_is_closure_of_real_open_arms xs hEdges hRSE hNo hYa hYb
  have hW : w=v := by
    have hwT : w∈faceVerts T := by rw [hVerts]; simp
    rw [hT,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hwT
    rcases (edge_eq_iff.mp (show edge r s=edge a b by simpa only [conePathClosure,h₁,h₂] using hFake)) with
      ⟨hra,hsb⟩|⟨hra,hsb⟩
    · exact (hwT.resolve_right (fun h' => h'.elim
        (fun hr=>hv 0 (hr.trans (hra.trans h₁.symm)))
        (fun hs=>hv (Fin.last J) (hs.trans (hsb.trans h₂.symm)))))
    · exact (hwT.resolve_right (fun h' => h'.elim
        (fun hr=>hv (Fin.last J) (hr.trans (hra.trans h₂.symm)))
        (fun hs=>hv 0 (hs.trans (hsb.trans h₁.symm)))))
  subst w
  have hOrdered : (xs 0=r ∧ xs (Fin.last J)=s) ∨ (xs 0=s ∧ xs (Fin.last J)=r) := by
    rcases edge_eq_iff.mp (show edge r s=edge (xs 0) (xs (Fin.last J)) from hFake) with h'|h'
    · exact Or.inl ⟨h'.1.symm,h'.2.symm⟩
    · exact Or.inr ⟨h'.2.symm,h'.1.symm⟩
  have direct (ys : Fin (J+1)↪ℕ) (hV : ∀ i,v≠ys i)
      (hR : ys 0=r) (hS : ys (Fin.last J)=s)
      (hSeedY : faceEdges T=conePathSeed v ys)
      (hI : within (conePathVertices v ys) g.toFinset=conePathCore v ys)
      (hDone : conePathVertices v ys⊆advance P (faceVerts T) full)
      (hSafe : extraSnapshot P (conePathCore v ys) (conePathVertices v ys) full=∅) :
      OpenWedgeChartCore.owns T v (edge v r) (edge r s) P full ⟨J,ys⟩ := by
    refine ⟨⟨hJ,hV,?_,hSeedY,hI,?_,?_⟩,hDone,?_⟩
    · rw [hT,hR,hS]
    · simp only [coneSpoke,hR]
    · simp only [conePathClosure,hR,hS]
    · simpa only [OpenWedgeChartCore.support,hI] using hSafe
  rcases hOrdered with ⟨hR,hS⟩|⟨hS,hR⟩
  · exact ⟨⟨J,xs⟩,direct xs hv hR hS hEdges hInd hKnown hClean⟩
  · let ys := reverseConeLabels xs
    exact ⟨⟨J,ys⟩,direct ys (fun i=>hv i.rev)
      (by simpa [ys] using hR) (by simpa [ys] using hS)
      (by simpa [ys] using hEdges) (by simpa [ys] using hInd)
      (by simpa [ys] using hKnown) (by simpa [ys] using hClean)⟩

end
end JSP960.TrueFourCycle
