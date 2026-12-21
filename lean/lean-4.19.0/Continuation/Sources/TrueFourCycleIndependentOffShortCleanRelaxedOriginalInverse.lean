module

public import TrueFourCycleIndependentOffShortRelaxedOriginalInverse
public import TrueFourCycleIndependentOffShortCleanBackwardNoParent
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- A clean reversed incidence chain never reuses a face and cannot
reuse the already enrolled local fork. No global distinct-clock
condition is imposed on the discarded descendants. -/
theorem off_short_clean_decorated_no_reused_face
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (B : List (OffNativeTrunkStep G T)) (s : OffFreshBackwardState G)
    (e : CutEdge G) (σ : Offer)
    (hB : offNativeTrunkChain hw s.1 B e)
    (hx : s.1.val.1∈s.2) (hy : s.1.val.2∈s.2)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hσ : faceVerts σ⊆s.2)
    (hClean : ∀ i,¬offFreshActualBadLabelAt s (B.map OffNativeTrunkStep.move) i) :
    (B.map (fun a=>some a.face.val)).Nodup ∧
      some σ∉B.map (fun a=>some a.face.val) := by
  let M := B.map OffNativeTrunkStep.move
  have hLeg := off_native_decorated_moves_legal hw B s e hB
  have hN := off_short_clean_backward_faces_nodup hw M s hx hy hSort hLeg hClean
  have hMap : B.map (fun a=>some a.face.val) =
      (M.map Sigma.fst).map (fun τ : CutFace T=>some τ.val) := by
    simp [M,List.map_map,Function.comp_def,OffNativeTrunkStep.move]
  constructor
  · rw [hMap]
    exact hN.map (fun _ _ h=>Subtype.ext (Option.some.inj h))
  · intro h
    rw [hMap] at h
    obtain ⟨τ,hτ,hEq⟩ := List.mem_map.mp h
    have ht : τ.val=σ := Option.some.inj hEq
    have hSub : faceVerts τ.val⊆s.2 := ht.symm ▸ hσ
    exact off_short_repeated_face_detected M s τ hSub hτ hClean

theorem off_short_clean_relaxed_pair_is_original
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (B : List (OffNativeTrunkStep G T)) (s : OffFreshBackwardState G)
    (e : CutEdge G) (σ τ : Offer) (j j' : Edge) (U V : DegreeGateWord) (d : ℕ)
    (hB : offNativeTrunkChain hw s.1 B e)
    (hx : s.1.val.1∈s.2) (hy : s.1.val.2∈s.2)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hσ : faceVerts σ⊆s.2)
    (hClean : ∀ i,¬offFreshActualBadLabelAt s (B.map OffNativeTrunkStep.move) i)
    (hL : DegreeGateWordOfferOK T s.1.val (d-B.length) ((σ,j)::U) τ)
    (hR : DegreeGateWordOfferOK T s.1.val (d-B.length) ((σ,j')::V) τ)
    (hCut : ¬DegreeGateSharedIndex ((σ,j)::U) ((σ,j')::V) 1) :
    let P := B.reverse.map OffNativeTrunkStep.flip
    let D : OffShortRawParts := ⟨P.map OffNativeTrunkStep.raw,σ,j,j',U,V⟩
    D.earlier.length=B.length ∧ degreeGateWordEnd e.val D.earlier=s.1.val ∧
      offShortOriginalAdmitted T e.val d B.length τ D.leftWord D.rightWord := by
  obtain ⟨hN,hσ'⟩ := off_short_clean_decorated_no_reused_face hw B s e σ hB hx hy hSort hσ hClean
  exact off_short_relaxed_to_original_pair hw e s.1 B hB σ τ j j' U V d hN hσ' hL hR hCut

end
end JSP960.TrueFourCycle
