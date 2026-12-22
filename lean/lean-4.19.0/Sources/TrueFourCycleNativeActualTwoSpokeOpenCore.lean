module

public import TrueFourCycleNativeActualOrdinarySpokeArm
public import TrueFourCycleTwoBornColours
@[expose] public section

/-! An actual outside/outside first contact exposes the two
different ordinary seed arms. Distinct seed colours imply
disjoint label lists, not only distinct tips. The retained
ancestry size therefore bounds the total labelled open link. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section

private theorem actual_retain_single_tip_seed_ancestor
    {m : ℕ} (L : BirthLog m) (h0 : L.extra=∅) (d : SeedTag L.seed)
    {a x : Edge} (hA : a∈L.asResourceForest.retain {x}) :
    SeedAncestor L x (edgeColour L h0 d a).val := by
  classical
  obtain ⟨hNode,b,hb,hPath⟩ := Finset.mem_filter.mp hA
  have ha : a∈L.ordinary := by
    rw [ordinary_equals_nodes L h0]
    exact hNode
  have hEq : b=x := Finset.mem_singleton.mp hb
  subst b
  have hRev : Relation.ReflTransGen (L.asResourceForest.upOutside ∅) x a := by
    exact Relation.ReflTransGen.mono (r := Function.swap L.asResourceForest.step)
      (p := L.asResourceForest.upOutside ∅)
      (fun z y hz => ⟨hz.2.1, hz.1, Finset.notMem_empty _, Finset.notMem_empty _, hz.2.2⟩) x a hPath.swap
  have hCol := edgeColour_ancestor L h0 d ha
  exact ⟨hCol.1,hRev.trans hCol.2⟩

private theorem actual_retain_single_tip_same_root_colour
    {m : ℕ} (L : BirthLog m) (h0 : L.extra=∅) (d : SeedTag L.seed)
    {a x : Edge} (hA : a∈L.asResourceForest.retain {x}) (hX : x∈L.ordinary) :
    edgeColour L h0 d a=edgeColour L h0 d x :=
  Subtype.ext (seedAncestors_unique L (actual_retain_single_tip_seed_ancestor L h0 d hA)
    (edgeColour_ancestor L h0 d hX))

set_option maxHeartbeats 16000000 in
theorem actual_cross_born_spokes_have_disjoint_two_arms
    {m v x y : ℕ} (L : BirthLog m) (h0 : L.extra=∅)
    (d k j : SeedTag L.seed) (hNe : k≠j) (hv : L.rank v=0)
    (hx : vertexColour L h0 d x=some k) (hy : vertexColour L h0 d y=some j)
    (hX : edge v x∈L.ordinary) (hY : edge v y∈L.ordinary) :
    ∃ (a c : ℕ) (P : SeedAnchoredOneExtraPath L.asEnrollment v a c (edge x y)),
      P.ltip=x ∧ P.rtip=y ∧ L.rank a=0 ∧ L.rank c=0 ∧
      edge v a=k.val ∧ edge v c=j.val ∧
      P.labels.Nodup ∧ 4≤P.labels.length ∧
      P.labels.length≤(L.asResourceForest.retain {edge v x}).card+
        (L.asResourceForest.retain {edge v y}).card := by
  classical
  have hP := pivotResource_ordinary L h0
  obtain ⟨a,A,ha,hSeedA,hA,hLenA⟩ := actual_ordinary_spoke_arm_uses_only_tip_ancestors L hP hv x hX
  obtain ⟨c,C,hc,hSeedC,hC,hLenC⟩ := actual_ordinary_spoke_arm_uses_only_tip_ancestors L hP hv y hY
  have hK : edgeColour L h0 d (edge v x)=k := by
    rw [edge_comm]
    exact ordinary_edgeColour_of_born_endpoint L h0 d k hx (by rwa [edge_comm])
  have hJ : edgeColour L h0 d (edge v y)=j := by
    rw [edge_comm]
    exact ordinary_edgeColour_of_born_endpoint L h0 d j hy (by rwa [edge_comm])
  have hE₁ : edge v a=k.val := by
    rw [←edgeColour_seed L h0 d hSeedA,actual_retain_single_tip_same_root_colour L h0 d
      (hA a List.mem_cons_self) hX,hK]
  have hE₂ : edge v c=j.val := by
    rw [←edgeColour_seed L h0 d hSeedC,actual_retain_single_tip_same_root_colour L h0 d
      (hC c List.mem_cons_self) hY,hJ]
  have hApart : List.Disjoint (a::A.rest) (c::C.rest) := by
    intro z hz hZ
    have H₁ := actual_retain_single_tip_same_root_colour L h0 d (hA z hz) hX
    have H₂ := actual_retain_single_tip_same_root_colour L h0 d (hC z hZ) hY
    exact hNe (hK.symm.trans (H₁.symm.trans (H₂.trans hJ)))
  have hx' : L.rank x≠0 := by
    intro hZ
    have H := vertexColour_seed_iff L h0 d x
    have hMem : x∈L.enrolled := endpoint_enrolled_of_ordinary L (by rwa [edge_comm] : edge x v∈L.ordinary)
      (by simp : x∈edgeEnds (edge x v))
    rcases Finset.mem_union.mp hMem with hInit|hBorn
    · have hh := H.mp hInit
      rw [hx] at hh
      cases hh
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hBorn
      exact (L.freshRank i).ne' hZ
  have hy' : L.rank y≠0 := by
    intro hZ
    have H := vertexColour_seed_iff L h0 d y
    have hMem : y∈L.enrolled := endpoint_enrolled_of_ordinary L (by rwa [edge_comm] : edge y v∈L.ordinary)
      (by simp : y∈edgeEnds (edge y v))
    rcases Finset.mem_union.mp hMem with hInit|hBorn
    · have hh := H.mp hInit
      rw [hy] at hh
      cases hh
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hBorn
      exact (L.freshRank i).ne' hZ
  have hRestA : A.rest≠[] := by
    intro he
    have hh := A.endAt
    rw [he,List.getLast?_singleton,Option.some.injEq] at hh
    exact hx' (hh ▸ ha)
  have hRestC : C.rest≠[] := by
    intro he
    have hh := C.endAt
    rw [he,List.getLast?_singleton,Option.some.injEq] at hh
    exact hy' (hh ▸ hc)
  let P : SeedAnchoredOneExtraPath L.asEnrollment v a c (edge x y) := ⟨x,y,rfl,A,C⟩
  refine ⟨a,c,P,rfl,rfl,ha,hc,hE₁,hE₂,?_,?_,?_⟩
  · unfold SeedAnchoredOneExtraPath.labels P
    refine List.nodup_append'.mpr ⟨A.simple,List.nodup_reverse.mpr C.simple,?_⟩
    intro z hz hZ
    exact hApart hz (List.mem_reverse.mp hZ)
  · have h₁ := List.length_pos_of_ne_nil hRestA
    have h₂ := List.length_pos_of_ne_nil hRestC
    unfold SeedAnchoredOneExtraPath.labels P
    simp only [List.length_append,List.length_reverse,List.length_cons]
    omega
  · unfold SeedAnchoredOneExtraPath.labels P
    simp only [List.length_append,List.length_reverse]
    exact Nat.add_le_add hLenA hLenC

end
end JSP960.TrueFourCycle
