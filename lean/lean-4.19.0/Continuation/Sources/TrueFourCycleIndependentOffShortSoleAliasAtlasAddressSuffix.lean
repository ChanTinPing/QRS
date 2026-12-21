module

public import TrueFourCycleIndependentOffShortSoleAliasActualAtlasArm
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def offShortAtlasPaintArm (C : DegreeGateCoverChart) (W : List (Offer×Edge)) :
    DegreeGateWord := W.map (fun tf=>(C.physical tf.1,degreeGatePaintEdge C.φ tf.2))

private theorem off_short_atlas_arm_snoc
    (C : DegreeGateCoverChart) (e : Edge) (W : List (Offer×Edge)) (t : Offer) (q : Edge)
    (hW : OffShortAtlasArm C e W (degreeGateBirthParent t))
    (ht : t∈C.roster) (hq : degreeGateBirthChild t q) :
    OffShortAtlasArm C e (W++[(t,q)]) q := by
  have extend (a f : Edge) (V : List (Offer × Edge))
      (hV : OffShortAtlasArm C a V f) :
      f = degreeGateBirthParent t → OffShortAtlasArm C a (V ++ [(t,q)]) q := by
    induction hV with
    | empty f =>
        intro hf
        subst f
        exact OffShortAtlasArm.step ht hq (OffShortAtlasArm.empty _)
    | step h₁ h₂ _ ih =>
        intro hf
        exact OffShortAtlasArm.step h₁ h₂ (ih hf)
  exact extend e _ W hW rfl

/-- Splitting a canonical actual address at a literal prefix also
splits the genuine birth path. No ancestry is inferred from physical
edge equality alone. -/
theorem off_short_actual_atlas_address_suffix
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e : Edge) (he : e∈C.graph) (w : DegreeGateWord) :
    ∀ (q : Edge) (hq : q∈C.graph),
    degreeGateResourceAddress C hs q hq=degreeGateResourceAddress C hs e he++w →
    ∃ W,OffShortAtlasArm C e W q ∧ offShortAtlasPaintArm C W=w := by
  induction w using List.reverseRecOn with
  | nil =>
    intro q hq h
    have heq := degree_gate_resource_address_injective C hs q e hq he
      (by simpa only [List.append_nil] using h)
    subst q
    exact ⟨[],OffShortAtlasArm.empty _,rfl⟩
  | append_singleton w s ih =>
    intro q hq h
    have hn : q≠(0,1) := by
      intro hR
      subst q
      rw [degree_gate_resource_address_root] at h
      have hLen := congrArg List.length h
      simp at hLen
      omega
    let t := degreeGateBirthOf hs q hq hn
    have ht := degree_gate_birth_of_spec hs q hq hn
    let p := degreeGateBirthParent t
    have hp := (degree_gate_tree_parent_decreases C q t ht.1 ht.2).1
    rw [degree_gate_resource_address_step C hs q hq hn,←List.append_assoc] at h
    change degreeGateResourceAddress C hs p hp++[(C.physical t,degreeGatePaintEdge C.φ q)]=
      (degreeGateResourceAddress C hs e he++w)++[s] at h
    have hLast : (C.physical t,degreeGatePaintEdge C.φ q)=s := by
      simpa using congrArg List.getLast? h
    rw [hLast] at h
    obtain ⟨W,hW,hPaint⟩ := ih p hp (List.append_cancel_right h)
    refine ⟨W++[(t,q)],off_short_atlas_arm_snoc C e W t q hW ht.1 ht.2,?_⟩
    simp only [offShortAtlasPaintArm,List.map_append,List.map_singleton] at hPaint ⊢
    rw [hPaint,hLast]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
