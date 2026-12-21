module

public import TrueFourCycleNativeDeclaredReverseExtra
@[expose] public section

/-! Preplanting cannot conceal an actual birth with a parent outside
the declared support. The first-introduction filter removes exactly
that birth row, and no other retained row owns either of its two
literal newly created resources. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 9500000 in
theorem clean_preplant_covers_original_birth_rows
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {seed core : Finset Edge} {seen ext : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset)
    (hKnown : ext⊆advance P seen full)
    (hClean : extraSnapshot P core (seen∪ext) full=∅) :
    let L := h.birthLog P hHost hCanon hSeed
    ∀ i, L.label i∈ext → ∀ b, L.bornEdge i b∈core := by
  classical
  intro L i hi b
  have hAdv : advance P (seen∪ext) full=advance P seen full := by
    rw [actual_advance_union_start,Finset.union_eq_left.mpr hKnown]
  have hLayer : L.bornEdge i b∈within (advance P seen full) g.toFinset := by
    have hZ := L.ordinaryWithin (L.bornEdge_ordinary i b)
    have hEq : L.enrolled=advance P seen full := h.birthLog_enrolled P hHost hCanon hSeed
    exact hEq ▸ hZ
  have hNew : within (advance P (seen∪ext) full) g.toFinset⊆
      core∪listedBirthEdges (firstIntroductions (seen∪ext) (timelineVisits P full)) :=
    Finset.sdiff_eq_empty_iff_subset.mp hClean
  rcases Finset.mem_union.mp (hNew (hAdv.symm ▸ hLayer)) with hCore|hBorn
  · exact hCore
  · rw [firstIntroductions_union_filter] at hBorn
    obtain ⟨v,hv,c,hEq⟩ := mem_listedBirthEdges.mp hBorn
    obtain ⟨hvOld,hvNo⟩ := List.mem_filter.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hvOld
    let k : Fin (firstIntroductions seen (timelineVisits P full)).length := ⟨j,hj⟩
    change L.bornEdge k c=L.bornEdge i b at hEq
    have hKi := congrArg Prod.fst (L.birth_code_injective
      (show L.bornEdge (k,c).1 (k,c).2=L.bornEdge (i,b).1 (i,b).2 from hEq))
    change k=i at hKi
    have hNo : L.label k∉ext := of_decide_eq_true hvNo
    exact (hNo (hKi.symm ▸ hi)).elim

end
end JSP960.TrueFourCycle

