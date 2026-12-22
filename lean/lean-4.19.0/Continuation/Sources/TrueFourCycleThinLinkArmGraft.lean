module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkArmGraft
public import TrueFourCycleIndependentOffShortSoleAliasStoppedWheelBank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A literal path on the same frozen link with the previous face
omitted. This admits a closed single arm if its only repetition
is at its endpoints and its length is at least three. -/
def OffThinLinkChain (G : Graph) (x : ℕ) : ℕ → Option ℕ → List ℕ → Prop
  | _,_,[] => True
  | s,p,y::R =>
    x≠s ∧ x≠y ∧ s≠y ∧ some y≠p ∧
    edge x s∈G.toFinset ∧ edge x y∈G.toFinset ∧ edge s y∈G.toFinset ∧
    OffThinLinkChain G x y (some s) R

def OffThinLinkParent (x s : ℕ) (p : Option ℕ) (τ : Option Offer) : Prop :=
  match p,τ with
  | none,none => True
  | some z,some t => faceVerts t={x,s,z}
  | _,_ => False

/-- Build the unique actual ordered word from the actual link
labels. The selected face is read from the actual live catalogue,
and the recursion preserves the preceding physical face. -/
theorem off_thin_link_chain_graft
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x s : ℕ) (p : Option ℕ) (τ : Option Offer) (R : List ℕ)
    (hP : OffThinLinkParent x s p τ) (hR : OffThinLinkChain G x s p R) :
    ∃ W : DegreeGateWord,
      OffShortAliasRimTrace x s R W ∧
      degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) (edge x s) τ W ∧
      W.length=R.length ∧
      degreeGateWordEnd (edge x s) W=edge x (R.getLast?.getD s) := by
  induction R generalizing s p τ with
  | nil => exact ⟨[],trivial,trivial,rfl,rfl⟩
  | cons y R ih =>
    obtain ⟨hxs,hxy,hsy,hpy,h₁,h₂,h₃,hTail⟩ := hR
    obtain ⟨t,⟨ht,hFace⟩,_⟩ := off_native_link_three_live_offer N G hG x s y hxs hxy hsy h₁ h₂ h₃
    have hParent : some t≠τ := by
      intro he
      subst τ
      cases hp : p with
      | none => simp [OffThinLinkParent,hp] at hP
      | some z =>
        have hSame : ({x,s,y}:Finset ℕ)={x,s,z} := hFace.symm.trans (by simpa [OffThinLinkParent,hp] using hP)
        have hz : y∈({x,s,z}:Finset ℕ) := hSame ▸ (by simp)
        have hyz : y=z := by simpa [hxy.symm,hsy.symm] using hz
        exact hpy (by simp [hp,hyz])
    have hParentNext : OffThinLinkParent x y (some s) (some t) := by
      change faceVerts t={x,y,s}
      rw [hFace]
      ext z
      simp only [mem_insert,mem_singleton]
      tauto
    obtain ⟨W,hTrace,hAllowed,hLen,hEnd⟩ := ih y (some s) (some t) hParentNext hTail
    have hp₁ : edge x s∈t.edges := by
      apply mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hxs⟩) <;> rw [hFace] <;> simp
    have hp₂ : edge x y∈t.edges := by
      apply mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hxy⟩) <;> rw [hFace] <;> simp
    have hNe : edge x y≠edge x s := by
      intro h
      rcases edge_eq_iff.mp h with h|h
      · exact hsy h.2.symm
      · exact hxs h.1
    refine ⟨(t,edge x y)::W,⟨hFace,rfl,hsy,hTrace⟩,
      ⟨ht,hParent,hp₁,hp₂,hNe,hAllowed⟩,by simp [hLen],?_⟩
    have hStep : degreeGateWordEnd (edge x s) ((t,edge x y)::W)=degreeGateWordEnd (edge x y) W := by
      simpa [degreeGateWordEnd] using degree_gate_word_end_append (edge x s) [(t,edge x y)] W
    rw [hStep,hEnd]
    cases R <;> simp [List.getLast?]

theorem off_thin_link_chain_graft_unique
    (x s : ℕ) (R : List ℕ) (W V : DegreeGateWord)
    (hW : OffShortAliasRimTrace x s R W) (hV : OffShortAliasRimTrace x s R V) :
    W=V :=
  off_short_alias_rim_trace_unique x s R W V hW hV

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
