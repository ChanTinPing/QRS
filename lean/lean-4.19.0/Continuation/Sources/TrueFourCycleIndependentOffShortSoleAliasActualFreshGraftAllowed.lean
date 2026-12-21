module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshLocalPortAdmit
public import TrueFourCycleIndependentOffShortCleanBackwardNoParent
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

private theorem off_short_fresh_decorated_no_parent_of_distinct_faces
    {G : Graph} {T : Finset Offer}
    (D : List (OffNativeTrunkStep G T)) (p : Option Offer)
    (h : (D.map OffNativeTrunkStep.face).Nodup)
    (hp : ∀ t∈D,p≠some t.face.val) :
    offNativeTrunkNoParent p D := by
  induction D generalizing p with
  | nil => trivial
  | cons t D ih =>
    obtain ⟨ht,hD⟩ := List.nodup_cons.mp h
    refine ⟨(hp t List.mem_cons_self).symm,ih (some t.face.val) hD ?_⟩
    intro f hf hEq
    have he : t.face=f.face := Subtype.ext (Option.some.inj hEq)
    exact ht (he.symm ▸ List.mem_map.mpr ⟨f,hf,rfl⟩)

/-- Every clean actual backwards word can be glued to either
positive arm of the same local σ. Neither reversing the trunk
nor attaching σ loses a hidden omission factor. -/
theorem off_short_fresh_clean_actual_graft_is_allowed
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (e f : CutEdge G) (D : List (OffNativeTrunkStep G T))
    (hD : offNativeTrunkChain hw f D e)
    (σ : Offer) (s t : Edge) (W V : DegreeGateWord)
    (hW : degreeGateAllowedWord T f.val none ((σ,s)::W))
    (hV : degreeGateAllowedWord T f.val none ((σ,t)::V)) :
    let S : OffFreshBackwardState G := (f,offNativePairFootprint f.val ((σ,s)::W) ((σ,t)::V))
    let P := (D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
    (∀ j,¬offFreshActualBadLabelAt S (D.map OffNativeTrunkStep.move) j) →
      degreeGateAllowedWord T e.val none P ∧
      degreeGateAllowedWord T e.val none (P++(σ,s)::W) ∧
      degreeGateAllowedWord T e.val none (P++(σ,t)::V) := by
  intro S P hClean
  let F := D.reverse.map OffNativeTrunkStep.flip
  have hEnd : offNativeTrunkChain hw e F f := off_native_trunk_chain_reverse hw D f e hD
  have hLeg := off_native_decorated_moves_legal hw D S e hD
  have h₁ : f.val.1∈S.2 := by simp [S,offNativePairFootprint]
  have h₂ : f.val.2∈S.2 := by simp [S,offNativePairFootprint]
  have hFaces := off_short_clean_backward_faces_nodup hw (D.map OffNativeTrunkStep.move)
    S h₁ h₂ hSort hLeg hClean
  have hNodup : (F.map OffNativeTrunkStep.face).Nodup := by
    simp only [F,List.map_map,Function.comp_def,OffNativeTrunkStep.flip,List.map_reverse,List.nodup_reverse]
    simpa only [List.map_map,Function.comp_def,OffNativeTrunkStep.move] using hFaces
  have hp : degreeGateAllowedWord T e.val none P :=
    (off_native_decorated_raw_allowed hw F e f none hEnd).mpr
      (off_short_fresh_decorated_no_parent_of_distinct_faces F none hNodup (by simp))
  have hSigma : faceVerts σ⊆S.2 := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hx))
  let τ : CutFace T := ⟨σ,hW.1⟩
  have hOut : τ∉(D.map OffNativeTrunkStep.move).map Sigma.fst :=
    fun h=>off_short_repeated_face_detected (D.map OffNativeTrunkStep.move) S τ hSigma h hClean
  have hLast : some σ≠degreeGateWordLast none P := by
    intro h
    unfold degreeGateWordLast at h
    cases hp : P.getLast? with
    | none => simp [hp] at h
    | some u =>
      have he : σ=u.1 := by simpa [hp] using h
      obtain ⟨x,hx,hx'⟩ := List.mem_map.mp (List.mem_of_getLast? hp)
      have hFace : x.face=τ := Subtype.ext ((congrArg Prod.fst hx').trans he.symm)
      have hx₀ : x.face∈D.map OffNativeTrunkStep.face := by
        simpa only [F,List.map_map,Function.comp_def,OffNativeTrunkStep.flip,List.map_reverse,List.mem_reverse] using
          (List.mem_map.mpr ⟨x,hx,rfl⟩ : x.face∈F.map OffNativeTrunkStep.face)
      exact hOut (by simpa only [List.map_map,Function.comp_def,OffNativeTrunkStep.move,hFace] using hx₀)
  have hf : degreeGateWordEnd e.val P=f.val := off_native_decorated_raw_end hw F e f hEnd
  refine ⟨hp,?_,?_⟩
  · apply (off_native_allowed_word_glue T e.val none P ((σ,s)::W)).mpr
    rw [hf]
    exact ⟨hp,(off_short_reroot_first_offer_exact T f.val _ (σ,s) W).mpr ⟨hW,hLast⟩⟩
  · apply (off_native_allowed_word_glue T e.val none P ((σ,t)::V)).mpr
    rw [hf]
    exact ⟨hp,(off_short_reroot_first_offer_exact T f.val _ (σ,t) V).mpr ⟨hV,hLast⟩⟩

end
end JSP960.TrueFourCycle
