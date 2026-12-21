module

public import TrueFourCycleBirthAttachments
@[expose] public section

/-! Two registered attachment lanes do not share an unbanned physical
candidate. Its third vertex need not have been positively used: two
registered focus edges already prove that the face is registered.
This is a result about one declared support, not conditioning on
the realized transcript. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def registeredLaneCatalog {m : ℕ} (L : BirthLog m) (offers : Finset Offer) (i : Edge) :
    Finset Offer := by
  classical
  let F := birthLogBoundaryForest L (L.repairMarks offers)
  exact offers.filter fun T => enabled L.seed T = true ∧ ¬ faceEdges T ⊆ F.core ∧
    ∃ e ∈ F.nodes, e ∈ faceEdges T ∧ F.nearestCore e = i

theorem registered_lane_catalogues_disjoint {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (hOffers : ∀ T ∈ offers, faceEdges T ⊆ L.host) {i j : Edge} (hne : i ≠ j) :
    Disjoint (registeredLaneCatalog L offers i) (registeredLaneCatalog L offers j) := by
  classical
  let F := birthLogBoundaryForest L (L.repairMarks offers)
  apply Finset.disjoint_left.mpr
  intro T hi hj
  obtain ⟨hT,hEnabled,hNo,e,heN,heF,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,_,_,f,hfN,hfF,hf⟩ := Finset.mem_filter.mp hj
  have hEF : e ≠ f := fun heq => hne (he.symm.trans ((congrArg F.nearestCore heq).trans hf))
  have heSeen := (Finset.mem_filter.mp heN).2
  have hfSeen := (Finset.mem_filter.mp hfN).2
  have hSeen := two_focus_resources_enroll_face heF hfF hEF
    heSeen.1 heSeen.2 hfSeen.1 hfSeen.2
  have hAd : L.asEnrollment.admitted T :=
    ⟨L.known_face_registered T (hOffers T hT) hSeen,hEnabled⟩
  obtain ⟨o,_,hOwner⟩ := (admitted_face_core_or_single_lane L offers hT hAd).resolve_left hNo
  exact hne (he.symm.trans ((hOwner e heF).trans ((hOwner f hfF).symm.trans hf)))

end
end JSP960.TrueFourCycle
