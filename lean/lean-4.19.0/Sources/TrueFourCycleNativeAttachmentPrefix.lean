module

public import TrueFourCycleNativePreplantedAttachment
public import BookJointSurvivalExtraMonotone
@[expose] public section

/-! A lane name assigned to an already enrolled resource is
predictable. Extending a clean prefix may add ordinary vertices,
but it cannot change the root reached by the existing resource's
literal first-birth ancestry. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem RootedBoundaryForest.ownerAt_agrees_of_parent_extension
    (F F' : RootedBoundaryForest V) (hCore : F.core=F'.core)
    (hPar : ∀ e∈F.nodes,F.parent e=F'.parent e) (m : ℕ) :
    ∀ e∈F.nodes,F.ownerAt m e=F'.ownerAt m e := by
  induction m with
  | zero => intro e he; simp [RootedBoundaryForest.ownerAt,hCore]
  | succ m ih =>
    intro e he
    have hp := hPar e he
    by_cases hc : e∈F.core
    · simp [RootedBoundaryForest.ownerAt,hc,hCore ▸ hc]
    · have hc' : e∉F'.core := hCore ▸ hc
      cases hE : F.parent e with
      | none => simp [RootedBoundaryForest.ownerAt,hc,hc',hE,←hp]
      | some p =>
        simp only [RootedBoundaryForest.ownerAt,hc,hc',ite_false,hE,←hp]
        exact ih p (F.older e he p hE).1

theorem RootedBoundaryForest.nearestCore_agrees_of_parent_extension
    (F F' : RootedBoundaryForest V) (hCore : F.core=F'.core) (hNodes : F.nodes⊆F'.nodes)
    (hPar : ∀ e∈F.nodes,F.parent e=F'.parent e) {e : V} (he : e∈F.nodes) :
    F.nearestCore e=F'.nearestCore e := by
  let k := max (F.rank e) (F'.rank e)
  exact (F.ownerAt_independent (F.rank e) e he le_rfl k (le_max_left _ _)).trans
    ((F.ownerAt_agrees_of_parent_extension F' hCore hPar k e he).trans
      (F'.ownerAt_independent (F'.rank e) e (hNodes he) le_rfl k (le_max_right _ _)).symm)

variable {O C : Type*} {g : Graph} {os : List Offer}

private theorem firstIntroductions_parent_of_old_step
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seen : Finset ℕ} {seed : Finset Edge} {xs : List (Action C O)}
    (h : Chronology P seen xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (v : PivotVisit) (hv : v∈firstIntroductions seen (timelineVisits P xs)) (b : Bool) :
    (h.birthLog P hHost hCanon hSeed).resourceParent (edge v.third (v.pivot b)) =
      some (edge (v.pivot false) (v.pivot true)) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
  exact (h.birthLog P hHost hCanon hSeed).resourceParent_birth ⟨j,hj⟩ b

theorem actual_first_birth_parent_unchanged_by_clean_extension
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seen : Finset ℕ} {seed : Finset Edge} {xs ys : List (Action C O)}
    (h : Chronology P seen (xs++ys))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hClean : extraSnapshot P seed seen xs=∅) :
    let old := (h.prefix P).birthLog P hHost hCanon hSeed
    let new := h.birthLog P hHost hCanon hSeed
    ∀ e∈within old.enrolled old.host,old.resourceParent e=new.resourceParent e := by
  classical
  intro old new e he
  have hEx : old.extra=∅ := ((h.prefix P).extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have heOrd : e∈old.ordinary := by
    have he' : e∈old.ordinary∪old.extra := old.enrolled_partition.symm ▸ he
    simpa only [hEx,Finset.union_empty] using he'
  rcases Finset.mem_union.mp heOrd with hBase|hBorn
  · have hsOld : old.resourceParent e=none := by
      unfold BirthLog.resourceParent
      apply dite_eq_right
      rintro ⟨⟨i,b⟩,he⟩
      change old.bornEdge i b=e at he
      exact old.bornEdge_not_seed i b (he.symm ▸ hBase)
    have hsNew : new.resourceParent e=none := by
      unfold BirthLog.resourceParent
      apply dite_eq_right
      rintro ⟨⟨i,b⟩,he⟩
      change new.bornEdge i b=e at he
      exact new.bornEdge_not_seed i b (he.symm ▸ hBase)
    exact hsOld.trans hsNew.symm
  · obtain ⟨⟨i,b⟩,_,he⟩ := Finset.mem_image.mp hBorn
    let vs := firstIntroductions seen (timelineVisits P xs)
    let v := vs.get i
    have hv : v∈vs := List.get_mem _ _
    have hn : v∈firstIntroductions seen (timelineVisits P (xs++ys)) := by
      rw [timelineVisits_append,firstIntroductions_append]
      exact List.mem_append_left _ hv
    change edge v.third (v.pivot b)=e at he
    subst e
    exact (firstIntroductions_parent_of_old_step P hHost (h.prefix P) hCanon hSeed v hv b).trans
      (firstIntroductions_parent_of_old_step P hHost h hCanon hSeed v hn b).symm

set_option maxHeartbeats 1400000 in
theorem clean_preplanted_attachment_is_prefix_predictable
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seen : Finset ℕ} {seed : Finset Edge} {xs ys : List (Action C O)}
    (h : Chronology P seen (xs++ys)) (offers : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hClean : extraSnapshot P seed seen (xs++ys)=∅) :
    let old := (h.prefix P).birthLog P hHost hCanon hSeed
    let new := h.birthLog P hHost hCanon hSeed
    let F := birthLogBoundaryForest old (old.repairMarks offers)
    let F' := birthLogBoundaryForest new (new.repairMarks offers)
    ∀ e∈F.nodes,F.nearestCore e=F'.nearestCore e := by
  intro old new F F' e he
  have hOld : extraSnapshot P seed seen xs=∅ := by
    have hm := extraSnapshot_monotone_append P hHost h hCanon hSeed
    rw [hClean] at hm
    exact Finset.subset_empty.mp hm
  have hEx : old.extra=∅ := ((h.prefix P).extraSnapshot_eq P hHost hCanon hSeed).symm.trans hOld
  have hEx' : new.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  have hCore : F.core=F'.core :=
    (birthLogBoundaryForest_of_empty_extra_core old offers hEx).trans
      (birthLogBoundaryForest_of_empty_extra_core new offers hEx').symm
  have hNodes : F.nodes⊆F'.nodes := by
    intro e he
    change e∈within old.enrolled g.toFinset at he
    change e∈within new.enrolled g.toFinset
    have ho := (h.prefix P).birthLog_enrolled P hHost hCanon hSeed
    have hn := h.birthLog_enrolled P hHost hCanon hSeed
    change old.enrolled=advance P seen xs at ho
    change new.enrolled=advance P seen (xs++ys) at hn
    rw [ho] at he
    rw [hn,advance_append]
    obtain ⟨heG,he₁,he₂⟩ := Finset.mem_filter.mp he
    have hm := advance_extends P (advance P seen xs) ys
    exact Finset.mem_filter.mpr ⟨heG,hm he₁,hm he₂⟩
  exact F.nearestCore_agrees_of_parent_extension F' hCore hNodes
    (actual_first_birth_parent_unchanged_by_clean_extension P hHost h hCanon hSeed hOld) he

end
end JSP960.TrueFourCycle

