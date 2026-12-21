module

public import TrueFourCycleIndependentOffShortTrueRootForkRoster
public import TrueFourCycleIndependentOffShortSoleAliasPostBirthDisjoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- No positive birth can lie on both actual spines at shared index
zero. This is address equality in the common synthetic chart, not a
claim that arbitrary physical offers have distinct types. -/
theorem off_short_true_root_fork_formal_anchor
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : ∀ t∈C.roster,∀ u∈C.roster,t.c=u.c→t=u)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (x : ℕ)
    (hCut : ∀ j,¬DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) j)
    (hxE : x∈({e.1,e.2}:Finset ℕ)) (hxF : x∈({f.1,f.2}:Finset ℕ)) : x≤1 := by
  rcases off_short_actual_endpoint_birth_on_spine C hs e he x hxE with hx|⟨t,ht,hxt⟩
  · exact hx
  rcases off_short_actual_endpoint_birth_on_spine C hs f hf x hxF with hx|⟨u,hu,hxu⟩
  · exact hx
  have htR := (degree_gate_ancestral_births_geom C hs e he).1 (List.mem_toFinset.mpr ht)
  have huR := (degree_gate_ancestral_births_geom C hs f hf).1 (List.mem_toFinset.mpr hu)
  have hEq := hUnique t htR u huR (hxt.trans hxu.symm)
  subst u
  obtain ⟨j,hj,_⟩ := off_short_actual_common_formal_birth_shared_index C hs e f he hf t htR ht hu
  exact (hCut j hj).elim

theorem off_short_true_root_fork_two_arms
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : ∀ t∈C.roster,∀ u∈C.roster,t.c=u.c→t=u)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (x : ℕ)
    (hCut : ∀ j,¬DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) j)
    (hxE : x∈({e.1,e.2}:Finset ℕ)) (hxF : x∈({f.1,f.2}:Finset ℕ)) :
    ∃ (W V : List (Offer×Edge)),OffShortAtlasArm C (0,1) W e ∧
      OffShortAtlasArm C (0,1) V f ∧
      offShortAtlasPaintArm C W=degreeGateResourceAddress C hs e he ∧
      offShortAtlasPaintArm C V=degreeGateResourceAddress C hs f hf ∧
      x∈({0,1}:Finset ℕ) ∧
      (∀ z∈W,x∈({z.2.1,z.2.2}:Finset ℕ)) ∧
      (∀ z∈V,x∈({z.2.1,z.2.2}:Finset ℕ)) ∧
      Disjoint (W.map (fun z=>z.1.c)).toFinset (V.map (fun z=>z.1.c)).toFinset := by
  obtain ⟨s,hs₀,hS,W,hW,hPW⟩ := off_short_actual_atlas_prefix_resource C hs []
    (degreeGateResourceAddress C hs e he) e he rfl
  obtain ⟨t,ht₀,hT,V,hV,hPV⟩ := off_short_actual_atlas_prefix_resource C hs []
    (degreeGateResourceAddress C hs f hf) f hf rfl
  have hRoot (g : Edge) (hg : g∈C.graph) (h : degreeGateResourceAddress C hs g hg=[]) :
      g=(0,1) := by
    by_contra hn
    rw [degree_gate_resource_address_step C hs g hg hn] at h
    have hl := congrArg List.length h
    simp at hl
  have hsR := hRoot s hs₀ hS
  have htR := hRoot t ht₀ hT
  subst s t
  have hx := off_short_true_root_fork_formal_anchor C hs hUnique e f he hf x hCut hxE hxF
  obtain ⟨hxRoot,hxW⟩ := off_short_actual_atlas_anchor_persistence C (0,1) e W hW x hx hxE
  obtain ⟨_,hxV⟩ := off_short_actual_atlas_anchor_persistence C (0,1) f V hV x hx hxF
  refine ⟨W,V,hW,hV,hPW,hPV,hxRoot,hxW,hxV,?_⟩
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨⟨τ,g⟩,hg,hτ⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨⟨σ,j⟩,hj,hσ⟩ := List.mem_map.mp (List.mem_toFinset.mp hy')
  obtain ⟨hτR,hCone⟩ := off_short_actual_atlas_arm_step_cone C hs (0,1) e W hW hs₀ he τ g hg
  obtain ⟨hσR,hCone'⟩ := off_short_actual_atlas_arm_step_cone C hs (0,1) f V hV ht₀ hf σ j hj
  have htEq := hUnique τ hτR σ hσR (hτ.trans hσ.symm)
  subst σ
  obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp hCone
  obtain ⟨k,hk⟩ := (degree_gate_ancestor_at_all _ _).mp hCone'
  have h := hi.trans hk.symm
  have hVal := (degree_gate_common_ancestor_indices _ _ i k h).1
  have hkLt : i.val < (degreeGateResourceAddress C hs f hf).length := hVal.symm ▸ k.isLt
  have hIndex : (⟨i.val,hkLt⟩ : Fin (degreeGateResourceAddress C hs f hf).length) = k :=
    Fin.ext hVal
  exact hCut i.val ⟨i.isLt,hkLt,
    h.trans (congrArg (degreeGateAncestorAt (degreeGateResourceAddress C hs f hf)) hIndex).symm⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
