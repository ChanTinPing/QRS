module

public import TrueFourCycleIndependentOffNativeMinimalDisjointAtlasAges
public import TrueFourCycleIndependentOffNativeSharedUnequalActualPrefixAnchor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A prefix-ordinary linking vertex need not be exposed at either
final edge. A common positive-support label is nevertheless old
at both true common-prefix exits, by its unique formal birth. -/
theorem off_native_actual_common_support_vertex_old_at_fork
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : ∀ t∈C.roster,∀ u∈C.roster,t.c=u.c→t=u)
    (e f s t : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (hs₀ : s∈C.graph) (ht₀ : t∈C.graph)
    (A B : DegreeGateWord) (k x : ℕ)
    (hE : degreeGateResourceAddress C hs e he=degreeGateResourceAddress C hs s hs₀++A)
    (hF : degreeGateResourceAddress C hs f hf=degreeGateResourceAddress C hs t ht₀++B)
    (hLenS : (degreeGateResourceAddress C hs s hs₀).length=k)
    (hLenT : (degreeGateResourceAddress C hs t ht₀).length=k)
    (hCut : ∀ j,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) j↔j<k)
    (hxe : x∈degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGateAncestralBirths C hs e he).toFinset))
    (hxf : x∈degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGateAncestralBirths C hs f hf).toFinset)) :
    x≤s.2 ∧ x≤t.2 := by
  have hS : 1≤s.2 := by have H := (C.ord s hs₀).1; omega
  have hT : 1≤t.2 := by have H := (C.ord t ht₀).1; omega
  have read (g : Edge) (hg : g∈C.graph)
      (hx : x∈degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGateAncestralBirths C hs g hg).toFinset)) :
      x≤1 ∨ ∃ q∈degreeGateAncestralBirths C hs g hg,q.c=x := by
    rw [degree_gate_ancestral_vertices_eq _ (degree_gate_ancestral_births_geom C hs g hg).2.1] at hx
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · obtain ⟨q,hq,hx⟩ := mem_image.mp hx
      exact Or.inr ⟨q,List.mem_toFinset.mp hq,hx⟩
  rcases read e he hxe with hx|⟨r,hr,hxR⟩
  · exact ⟨hx.trans hS,hx.trans hT⟩
  rcases read f hf hxf with hx|⟨q,hq,hxQ⟩
  · exact ⟨hx.trans hS,hx.trans hT⟩
  have hrR := (degree_gate_ancestral_births_geom C hs e he).1 (List.mem_toFinset.mpr hr)
  have hqR := (degree_gate_ancestral_births_geom C hs f hf).1 (List.mem_toFinset.mpr hq)
  have hRQ := hUnique r hrR q hqR (hxR.trans hxQ.symm)
  subst q
  obtain ⟨j,hShared,hIndex⟩ := off_short_actual_common_formal_birth_shared_index C hs e f he hf r hrR hr hq
  have hj := (hCut j).mp hShared
  have hCone := off_short_ancestral_birth_is_strict_cone C hs e he r hrR hr
  obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp hCone
  have hiJ : i.val=j := by
    have hI := congrArg (fun z : DegreeGateWordOffer=>z.1.length) hi
    dsimp only at hI
    rwa [degree_gate_ancestor_at_length, hIndex] at hI
  have hiS : i.val<(degreeGateResourceAddress C hs s hs₀).length := by omega
  have hiT : i.val<(degreeGateResourceAddress C hs t ht₀).length := by omega
  have hiF : i.val<(degreeGateResourceAddress C hs f hf).length := by
    rw [hF,List.length_append]; omega
  have hShared' := hShared
  rw [←hiJ] at hShared'
  obtain ⟨_,_,hCommon⟩ := hShared'
  have hmS := off_native_ancestor_at_prefix hE i hiS
  have hmT := off_native_ancestor_at_prefix hF ⟨i.val,hiF⟩ hiT
  have hmT' := hmT.symm.trans (hCommon.symm.trans hi)
  have h₁ := off_native_atlas_ancestor_top_le_prefix C hs s hs₀ r hrR
    ((degree_gate_ancestor_at_all _ _).mpr ⟨⟨i.val,hiS⟩,hmS.symm.trans hi⟩)
  have h₂ := off_native_atlas_ancestor_top_le_prefix C hs t ht₀ r hrR
    ((degree_gate_ancestor_at_all _ _).mpr ⟨⟨i.val,hiT⟩,hmT'⟩)
  exact ⟨hxR.symm.trans_le h₁,hxR.symm.trans_le h₂⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
