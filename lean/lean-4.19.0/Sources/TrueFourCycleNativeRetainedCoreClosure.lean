module

public import TrueFourCycleNativeInducedRetainedCore
public import BookJointSurvivalPaidCount
@[expose] public section

/-! The canonical retained ancestry supplies the required geometric
closure for induced preplanting. This is not an assumption about
which old retained labels happen to be freshly discovered in one
replica. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {m : ℕ}

theorem preplant_retained_resource_endpoints
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅) :
    ∀ e∈L.asResourceForest.retain M,∀ x∈edgeEnds e,
      x∈preplantRetainedSeen L (L.retainedBirths M) := by
  classical
  intro e he
  induction h : L.resourceRank e using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    intro x hx
    have hNode : e∈within L.enrolled L.host := (Finset.mem_filter.mp he).1
    have ho : e∈L.ordinary := by
      rw [←L.enrolled_partition,hClean,Finset.union_empty] at hNode
      exact hNode
    rcases Finset.mem_union.mp ho with hSeed|hBirth
    · obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (L.seedWithin hSeed)
      rcases Finset.mem_insert.mp hx with rfl|heq
      · exact Finset.mem_union_left _ h₁
      · exact Finset.mem_union_left _ ((Finset.mem_singleton.mp heq).symm ▸ h₂)
    · obtain ⟨⟨i,b⟩,_,hB⟩ := Finset.mem_image.mp hBirth
      change L.bornEdge i b=e at hB
      have hRet : i∈L.retainedBirths M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hB.symm ▸ he⟩
      rw [←hB,BirthLog.bornEdge,edgeEnds_edge] at hx
      rcases Finset.mem_insert.mp hx with rfl|heq
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hRet,rfl⟩)
      · have hP : L.resourceParent e=some (edge (L.parent i false) (L.parent i true)) :=
          hB ▸ L.resourceParent_birth i b
        have hpR := L.asResourceForest.retain_closed M e he _ hP
        have hpD := L.asResourceForest.depth_strict e hNode _ hP
        have hPiv : x∈edgeEnds (edge (L.parent i false) (L.parent i true)) := by
          rw [Finset.mem_singleton.mp heq,edgeEnds_edge]
          cases b <;> simp
        exact ih _ (h ▸ hpD) _ hpR rfl x hPiv

theorem actual_retained_ancestry_preplants_induced
    (L : BirthLog m) (M : Finset Edge) (hClean : L.extra=∅) :
    within (preplantRetainedSeen L (L.retainedBirths M)) L.host =
      preplantRetainedPairs L (L.retainedBirths M) := by
  apply preplant_retained_exact_induced L (L.retainedBirths M) hClean
  intro i hi b
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hi).2
  have hp := L.asResourceForest.retain_closed M (L.bornEdge i a) ha _ (L.resourceParent_birth i a)
  apply preplant_retained_resource_endpoints L M hClean _ hp
  rw [edgeEnds_edge]
  cases b <;> simp

end
end JSP960.TrueFourCycle

