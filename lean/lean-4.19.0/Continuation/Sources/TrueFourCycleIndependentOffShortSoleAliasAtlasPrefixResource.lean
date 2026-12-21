module

public import TrueFourCycleIndependentOffShortSoleAliasFirstExitTop
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Literal selected positive address prefixes are actual formal
resources of that same replay chart. The suffix is recorded as real
formal calls, while the painted word remains unchanged. -/
theorem off_short_actual_atlas_prefix_resource
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (A w : DegreeGateWord) :
    ∀ (q : Edge) (hq : q∈C.graph),
    degreeGateResourceAddress C hs q hq=A++w →
    ∃ (e : Edge) (he : e∈C.graph),degreeGateResourceAddress C hs e he=A ∧
      ∃ W,OffShortAtlasArm C e W q ∧ offShortAtlasPaintArm C W=w := by
  induction w using List.reverseRecOn with
  | nil =>
    intro q hq h
    exact ⟨q,hq,by simpa only [List.append_nil] using h,[],OffShortAtlasArm.empty _,rfl⟩
  | append_singleton w j ih =>
    intro q hq h
    have hFull := h
    have hNot : q≠(0,1) := by
      intro hR
      subst q
      rw [degree_gate_resource_address_root] at h
      have hLen := congrArg List.length h
      simp only [List.length_nil,List.length_append,List.length_singleton] at hLen
      omega
    let t := degreeGateBirthOf hs q hq hNot
    have ht := degree_gate_birth_of_spec hs q hq hNot
    let p := degreeGateBirthParent t
    have hp := (degree_gate_tree_parent_decreases C q t ht.1 ht.2).1
    rw [degree_gate_resource_address_step C hs q hq hNot,←List.append_assoc] at h
    change degreeGateResourceAddress C hs p hp++[(C.physical t,degreeGatePaintEdge C.φ q)]=
      (A++w)++[j] at h
    have hJ : (C.physical t,degreeGatePaintEdge C.φ q)=j := by
      simpa using congrArg List.getLast? h
    rw [hJ] at h
    obtain ⟨e,he,hA,_⟩ := ih p hp (List.append_cancel_right h)
    have hQ : ∃ Z, OffShortAtlasArm C e Z q ∧
        offShortAtlasPaintArm C Z=w++[j] :=
      off_short_actual_atlas_address_suffix C hs e he (w++[j]) q hq (by rw [hA]; exact hFull)
    exact ⟨e,he,hA,hQ⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
