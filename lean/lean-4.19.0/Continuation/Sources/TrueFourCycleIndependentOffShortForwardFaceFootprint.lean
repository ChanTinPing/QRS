module

public import TrueFourCycleIndependentOffShortBackwardFaceFootprint
public import TrueFourCycleIndependentOffFreshAncestryPaintedWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

def offRawFaceVerts : DegreeGateWord → Finset ℕ
  | []=>∅
  | (τ,_)::W=>faceVerts τ ∪ offRawFaceVerts W

theorem off_native_raw_forward_face_footprint
    (T : Finset Offer) (W : DegreeGateWord) :
    ∀ e parent, degreeGateAllowedWord T e parent W →
      ({e.1,e.2}:Finset ℕ) ∪ ((degreeGatePhysicalWordLabels e W).map Prod.fst).toFinset =
        ({e.1,e.2}:Finset ℕ) ∪ offRawFaceVerts W := by
  induction W with
  | nil => intro e p h; simp [degreeGatePhysicalWordLabels,offRawFaceVerts]
  | cons st W ih =>
    rcases st with ⟨τ,f⟩
    intro e p hLeg
    obtain ⟨hT,hOld,hE,hF,hNe,hTail⟩ := hLeg
    have hEnds := face_edge_endpoints (mem_faceEdges.mpr hF)
    let z := degreeGateThird e τ
    have hFace : faceVerts τ={e.1,e.2,z} := off_faceVerts_eq_endpoints_third τ e hE
    have hSub : ({f.1,f.2}:Finset ℕ)⊆faceVerts τ := by
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hEnds.1
      · exact hEnds.2
    have hBase : ({e.1,e.2}:Finset ℕ) ∪ ({z}:Finset ℕ)=faceVerts τ := by
      rw [hFace]
      ext x
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    have hAbs : faceVerts τ ∪ ({f.1,f.2}:Finset ℕ)=faceVerts τ :=
      Finset.union_eq_left.mpr hSub
    have hIH := ih f (some τ) hTail
    simp only [degreeGatePhysicalWordLabels, degreeGatePhysicalWordLabel, List.map_cons,
      Prod.fst, List.toFinset_cons, offRawFaceVerts]
    change ({e.1,e.2}:Finset ℕ) ∪
      insert z (((degreeGatePhysicalWordLabels f W).map Prod.fst).toFinset) =
      ({e.1,e.2}:Finset ℕ) ∪ (faceVerts τ∪offRawFaceVerts W)
    have hEsub : ({e.1,e.2}:Finset ℕ)⊆faceVerts τ := by
      rw [←hBase]
      exact Finset.subset_union_left
    rw [←Finset.union_assoc,Finset.union_eq_right.mpr hEsub]
    have hLHS : ({e.1,e.2}:Finset ℕ) ∪
      insert z (((degreeGatePhysicalWordLabels f W).map Prod.fst).toFinset) =
      faceVerts τ ∪ (((degreeGatePhysicalWordLabels f W).map Prod.fst).toFinset) := by
      rw [←hBase]
      ext x
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [hLHS,←hAbs,Finset.union_assoc,hIH,←Finset.union_assoc,hAbs]

end
end JSP960.TrueFourCycle
