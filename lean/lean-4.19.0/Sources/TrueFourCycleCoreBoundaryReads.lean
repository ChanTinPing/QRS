module

public import TrueFourCyclePassiveRoster
@[expose] public section

/-! At a real clean-core boundary, a physical offer seen off the
retained core cannot also be seen from a different core or noncore
resource. The omitted birth face prevents a reverse duplicate even
when only one focus is initially known outside. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C : Type*} {g : Graph} {os : List Offer}

theorem actual_offcore_contact_unique_across_boundary
    (P : Presentation O C g os) (offers : Finset Offer)
    {seen : Finset ℕ} {xs : List (Action C O)} (hCh : Chronology P seen xs)
    (roots : Set C) (hC : Causal P.next (roots,∅) xs)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (seed : Finset Edge) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hOff : ∀ T ∈ os, T ∈ offers)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    {c d : C} {o p : O} (ho : Action.read c o ∈ xs) (hp : Action.read d p ∈ xs)
    {e f : Edge} (he : e ∈ (P.data c).focus) (hf : f ∈ (P.data d).focus)
    (heF : e ∈ faceEdges (P.kind o)) (hfF : f ∈ faceEdges (P.kind p))
    (hSame : P.kind o = P.kind p) :
    let L := hCh.birthLog P hHost hCanon hSeed
    let K := L.asResourceForest.retain (L.repairMarks offers)
    e ∈ L.ordinary → e ∉ seed → e ∉ K → e = f := by
  dsimp only
  let L := hCh.birthLog P hHost hCanon hSeed
  let K := L.asResourceForest.retain (L.repairMarks offers)
  intro heOrd heSeed heOut
  by_contra hNe
  have hr₁ := hCh.read_focus_known_at_end P ho
  have hr₂ := hCh.read_focus_known_at_end P hp
  have hx := hr₁.2 e he
  have hy := hr₂.2 f hf
  have hAll := two_focus_resources_enroll_face (hSame ▸ heF) hfF hNe hx.1 hx.2 hy.1 hy.2
  have hEnroll : L.enrolled = advance P seen xs := hCh.birthLog_enrolled P hHost hCanon hSeed
  have hT := (P.sound d p hr₂.1).1
  have hAd : L.asEnrollment.admitted (P.kind p) :=
    ⟨L.known_face_registered _ (hHost _ hT) (hEnroll.symm ▸ hAll),hEnabled _ hT⟩
  have hB : L.asEnrollment.birthFace (P.kind p) := by
    by_contra hn
    exact heOut (BirthLog.marks_in_retained_core L offers (Finset.mem_union_left _
      (exceptional_ordinary_contact_marked (hOff _ hT) hAd hn (hSame ▸ heF) heOrd)))
  obtain ⟨i,hi⟩ := L.birthFace_index hB
  have hO := (hCh.actual_outside_parent_orientation P hHost hC hCanon hSeed hEnabled hRoots
    offers hOff).1
  have hE : e = pivotResource L i := by
    rw [hSame,L.birthFace_edges i hi] at heF
    simp only [Finset.mem_insert,Finset.mem_singleton] at heF
    have hSpokeImpossible (b : Bool) (hSp : e = L.bornEdge i b) : False := by
      obtain ⟨T,hP,hOwn⟩ := hO c o ho e he heOrd heSeed heOut
      have hTY := L.ownsType_unique hOwn ⟨i,b,hSp,hi⟩
      exact (P.sound c o hr₁.1).2.1 (hSame.trans hTY.symm ▸ hP.symm)
    rcases heF with h | h | h
    · exact h
    · exact (hSpokeImpossible false h).elim
    · exact (hSpokeImpossible true h).elim
  rw [L.birthFace_edges i hi] at hfF
  simp only [Finset.mem_insert,Finset.mem_singleton] at hfF
  have impossible (b : Bool) (hSp : f = L.bornEdge i b) : False := by
    have hFB : L.resourceParent f = some e := by
      rw [hSp,hE]
      exact L.resourceParent_birth i b
    have hfOut : f ∉ K := fun h => heOut ((L.asResourceForest.retain_closed _ f h e) hFB)
    obtain ⟨T,hP,hOwn⟩ := hO d p hp f hf (hSp ▸ L.bornEdge_ordinary i b)
      (hSp ▸ L.bornEdge_not_seed i b) hfOut
    have hTY := L.ownsType_unique hOwn ⟨i,b,hSp,hi⟩
    exact (P.sound d p hr₂.1).2.1 (hTY.symm ▸ hP.symm)
  rcases hfF with h | h | h
  · exact hNe (hE.trans h.symm)
  · exact impossible false h
  · exact impossible true h

end
end JSP960.TrueFourCycle

