module

public import TrueFourCycleNativeActualSeedExpansion
public import BookJointSurvivalRepairMarks
@[expose] public section

/-! Absorb a bounded set of actual extra contacts into the
same retained preplant, without restarting the real tape.
All endpoints of all actual extras are selected by the
incident-birth marks. The original and enlarged stopped
runs carry exactly the same clock chronology. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {m : ℕ}

theorem retained_incident_birth_marks_cover_all_extra_endpoints
    (L : BirthLog m) (M : Finset Edge) (hM : L.incidentBirthMarks⊆M) :
    extraSupport L.extra⊆preplantRetainedSeen L (L.retainedBirths M) := by
  classical
  intro x hx
  obtain ⟨e,he,hxE⟩ := Finset.mem_biUnion.mp (show x∈L.extra.biUnion (fun a=>({a.1,a.2}:Finset ℕ)) from hx)
  have hEn : e∈within L.enrolled L.host := (Finset.mem_sdiff.mp he).1
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hEn
  have hX : x∈L.enrolled := by
    rcases Finset.mem_insert.mp hxE with rfl|hh
    · exact h₁
    · rwa [Finset.mem_singleton.mp hh]
  rcases Finset.mem_union.mp hX with hInit|hBorn
  · exact Finset.mem_union_left _ hInit
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hBorn
    have hMark : L.bornEdge i false∈M := hM (L.incidentBirthMarks_mark_locus i hx false)
    have hRet : L.bornEdge i false∈L.asResourceForest.retain M :=
      Finset.mem_filter.mpr ⟨L.ordinaryWithin (L.bornEdge_ordinary i _),_,hMark,.refl⟩
    have hI : i∈L.retainedBirths M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,false,hRet⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hI,rfl⟩)

theorem retained_resource_endpoints_after_absorbing_extras
    (L : BirthLog m) (M : Finset Edge) (hM : L.incidentBirthMarks⊆M) :
    ∀ e∈L.asResourceForest.retain M,∀ x∈edgeEnds e,
      x∈preplantRetainedSeen L (L.retainedBirths M) := by
  classical
  intro e he
  induction h : L.resourceRank e using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    intro x hx
    have hNode : e∈within L.enrolled L.host := (Finset.mem_filter.mp he).1
    rw [←L.enrolled_partition] at hNode
    rcases Finset.mem_union.mp hNode with ho|hExtra
    · rcases Finset.mem_union.mp ho with hSeed|hBirth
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
          have hpNode : e∈L.asResourceForest.nodes := (Finset.mem_filter.mp he).1
          have hpD := L.asResourceForest.depth_strict e hpNode _ hP
          have hPiv : x∈edgeEnds (edge (L.parent i false) (L.parent i true)) := by
            rw [Finset.mem_singleton.mp heq,edgeEnds_edge]
            cases b <;> simp
          exact ih _ (h ▸ hpD) _ hpR rfl x hPiv
    · exact retained_incident_birth_marks_cover_all_extra_endpoints L M hM
        (Finset.mem_biUnion.mpr ⟨e,hExtra,hx⟩)

set_option maxHeartbeats 3100000 in
theorem retained_preplant_with_absorbed_extras_is_exact_induced_scaffold
    (L : BirthLog m) (M : Finset Edge) (hM : L.incidentBirthMarks⊆M) :
    within (preplantRetainedSeen L (L.retainedBirths M)) L.host =
      preplantRetainedPairs L (L.retainedBirths M)∪L.extra := by
  classical
  let chosen := L.retainedBirths M
  let S := preplantRetainedSeen L chosen
  change within S L.host=preplantRetainedPairs L chosen∪L.extra
  have hParent (i : Fin m) (hi : i∈chosen) (b : Bool) : L.parent i b∈S := by
    obtain ⟨d,hd⟩ := (Finset.mem_filter.mp hi).2
    have hP := L.asResourceForest.retain_closed M (L.bornEdge i d) hd _ (L.resourceParent_birth i d)
    apply retained_resource_endpoints_after_absorbing_extras L M hM _ hP
    rw [edgeEnds_edge]
    cases b <;> simp
  have hV : S⊆L.enrolled := by
    intro x hx
    rcases Finset.mem_union.mp hx with hi|hi
    · exact Finset.mem_union_left _ hi
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  ext e
  constructor
  · intro he
    obtain ⟨hH,h₁,h₂⟩ := Finset.mem_filter.mp he
    have hEn : e∈within L.enrolled L.host := Finset.mem_filter.mpr ⟨hH,hV h₁,hV h₂⟩
    rw [←L.enrolled_partition] at hEn
    rcases Finset.mem_union.mp hEn with ho|hx
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp ho with hs|hb
      · exact Finset.mem_union_left _ hs
      · obtain ⟨⟨i,b⟩,_,hEdge⟩ := Finset.mem_image.mp hb
        change L.bornEdge i b=e at hEdge
        have hi : L.label i∈S := by
          have hl : L.label i∈edgeEnds e := by rw [←hEdge,BirthLog.bornEdge,edgeEnds_edge]; simp
          rcases Finset.mem_insert.mp hl with h1|hl
          · exact h1.symm ▸ h₁
          · exact (Finset.mem_singleton.mp hl).symm ▸ h₂
        have hIn : i∈chosen := by
          rcases Finset.mem_union.mp hi with hn|hm
          · exact (Nat.ne_of_gt (L.freshRank i) (L.initRank _ hn)).elim
          · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
            exact L.labelInj he ▸ hj
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i,b),Finset.mem_product.mpr ⟨hIn,Finset.mem_univ _⟩,hEdge⟩)
    · exact Finset.mem_union_right _ hx
  · intro he
    rcases Finset.mem_union.mp he with ho|hx
    · rcases Finset.mem_union.mp ho with hs|hb
      · obtain ⟨heG,he₁,he₂⟩ := Finset.mem_filter.mp (L.seedWithin hs)
        exact Finset.mem_filter.mpr ⟨heG,Finset.mem_union_left _ he₁,Finset.mem_union_left _ he₂⟩
      · obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hb
        have hChoice := (Finset.mem_product.mp hi).1
        have he : L.bornEdge i b∈L.host :=
          (Finset.mem_filter.mp (L.ordinaryWithin (L.bornEdge_ordinary i b))).1
        have hL : L.label i∈preplantRetainedSeen L chosen :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hChoice,rfl⟩)
        have hp := hParent i hChoice b
        refine Finset.mem_filter.mpr ⟨he,?_⟩
        change (edge (L.label i) (L.parent i b)).1∈_ ∧ (edge (L.label i) (L.parent i b)).2∈_
        rcases le_total (L.label i) (L.parent i b) with hx|hy
        · rw [edge_of_le hx]
          exact ⟨hL,hp⟩
        · rw [edge_comm,edge_of_le hy]
          exact ⟨hp,hL⟩
    · have hEnd := retained_incident_birth_marks_cover_all_extra_endpoints L M hM
      have hX₁ : e.1∈extraSupport L.extra := Finset.mem_biUnion.mpr ⟨e,hx,by simp⟩
      have hX₂ : e.2∈extraSupport L.extra := Finset.mem_biUnion.mpr ⟨e,hx,by simp⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1,hEnd hX₁,hEnd hX₂⟩

end
end JSP960.TrueFourCycle
