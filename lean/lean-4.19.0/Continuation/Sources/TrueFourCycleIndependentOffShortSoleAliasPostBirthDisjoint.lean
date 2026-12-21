module

public import TrueFourCycleIndependentOffShortSoleAliasActualArmAddress
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- A step of an actual decoded local arm is a strict cone of its
actual endpoint. The cone remembers the entire parent address. -/
theorem off_short_actual_atlas_arm_step_cone
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s f : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f) :
    ∀ (_hs₀ : s∈C.graph) (hf : f∈C.graph) (τ : Offer) (e : Edge),
    (τ,e)∈W → ∃ ht : τ∈C.roster,
      DegreeGateStrictCone (degreeGateOfferAddress C hs τ ht)
        (degreeGateResourceAddress C hs f hf) := by
  induction hW with
  | empty => intro hs₀ hf τ e h; simp at h
  | step ht hChild hTail ih =>
    rename_i t g f W
    intro hp hf τ e h
    have hg : g∈C.graph := by
      rcases hChild with rfl|rfl
      · exact (C.live t ht).2.2
      · exact (C.live t ht).2.1
    rcases List.mem_cons.mp h with h|h
    · cases h
      refine ⟨ht,degreeGatePaintEdge C.φ g,offShortAtlasPaintArm C W,?_⟩
      have H := off_short_actual_atlas_arm_address C hs _ _ _ (OffShortAtlasArm.step ht hChild hTail)
        hp hf
      simpa [offShortAtlasPaintArm,degreeGateOfferAddress,List.append_assoc] using H.symm
    · exact ih hg hf τ e h

/-- A birth after the common first exit cannot occur in both local
arms. Otherwise its same genuine ancestor address would produce a
second shared index. -/
theorem off_short_actual_alias_rim_postbirths_disjoint
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s t e f : Edge) (hs₀ : s∈C.graph) (ht₀ : t∈C.graph)
    (he : e∈C.graph) (hf : f∈C.graph)
    (W V : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) (hV : OffShortAtlasArm C t V f)
    (hCut : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i↔i<1)
    (hAfter : ∀ a g,(a,g)∈W→∀ ha : a∈C.roster,
      1≤(degreeGateOfferAddress C hs a ha).1.length) :
    Disjoint (W.map Prod.fst).toFinset (V.map Prod.fst).toFinset := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨⟨τ,g⟩,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨⟨τ',j⟩,hj,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  change τ'=τ at hEq
  subst τ'
  obtain ⟨ha,hCone⟩ := off_short_actual_atlas_arm_step_cone C hs s e W hW hs₀ he τ g hg
  obtain ⟨hb,hCone'⟩ := off_short_actual_atlas_arm_step_cone C hs t f V hV ht₀ hf τ j hj
  obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp hCone
  obtain ⟨j,hj⟩ := (degree_gate_ancestor_at_all _ _).mp hCone'
  have h := hi.trans hj.symm
  have hVal := (degree_gate_common_ancestor_indices _ _ i j h).1
  have hShared : DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i.val := by
    have hjLt : i.val < (degreeGateResourceAddress C hs f hf).length :=
      hVal.symm ▸ j.isLt
    refine ⟨i.isLt,hjLt,?_⟩
    have hIndex : (⟨i.val,hjLt⟩ : Fin (degreeGateResourceAddress C hs f hf).length) = j :=
      Fin.ext hVal
    exact h.trans (congrArg (degreeGateAncestorAt (degreeGateResourceAddress C hs f hf)) hIndex).symm
  have hI := (hCut i.val).mp hShared
  have hAfter' := hAfter τ g hg ha
  rw [←hi,degree_gate_ancestor_at_length] at hAfter'
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
