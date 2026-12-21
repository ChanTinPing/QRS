module

public import TerminalDegreeExactDefectSpines
@[expose] public section

/-! The diagnosed extra is a distinct physical resource. No retained
ordinary triangle other than the final entered one contains the fresh
end, and the final triangle does not contain the old extra end. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits BirthLedger OwnerLedger Chronological CanonicalDefect
open scoped List
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address R g os L) := Classical.decEq _

theorem degree_extra_not_in_selected_faces
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (rev : List (Event (Op R g os L))) (q : Op R g os L)
    (G : ExtraAt (spec hi (·=c)) rev q)
    (S : Finset (Address R g os L)) (born : Address R g os L→ℕ)
    (hOwn : ∀ o∈S.erase q.1,
      ∃ h : 0<G.before.state.data.rank (born o), (G.before.owners.birth (born o) h).occ.1=o) :
    edge G.z G.y∈g.toFinset ∧ G.z≠G.y ∧
      ∀ o∈S,¬(G.z∈faceVerts o.2.val ∧ G.y∈faceVerts o.2.val) := by
  classical
  have hzy : G.z≠G.y := fun h=>G.zNew (h.symm ▸ G.yOld)
  refine ⟨G.extra,hzy,?_⟩
  intro o ho hz
  by_cases hQ : o=q.1
  · subst o
    have h : faceVerts q.1.2.val={G.a,G.b,G.z} := G.vertices
    rw [h] at hz
    rcases mem_insert.mp hz.2 with hy|hy
    · exact G.ya hy
    · rcases mem_insert.mp hy with hy|hy
      · exact G.yb hy
      · exact hzy (mem_singleton.mp hy).symm
  · obtain ⟨hr,hK⟩:=hOwn o (mem_erase.mpr ⟨hQ,ho⟩)
    let B := G.before.owners.birth (born o) hr
    have h : faceVerts o.2.val={B.a,B.b,born o} := by
      have hB : faceVerts B.occ.1.2.val={B.a,B.b,born o} := B.vertices
      change B.occ.1=o at hK
      exact (congrArg (fun a=>faceVerts a.2.val) hK).symm.trans hB
    rw [h] at hz
    apply G.zNew
    rcases mem_insert.mp hz.1 with h1|h1
    · exact h1.symm ▸ B.aOld
    · rcases mem_insert.mp h1 with h1|h1
      · exact h1.symm ▸ B.bOld
      · exact (mem_singleton.mp h1).symm ▸ G.before.owners.rankKnown _ hr

#print axioms degree_extra_not_in_selected_faces
end
end JSP960.TerminalDegreeAdaptive
