module

public import TrueFourCycleForwardEnumeration
@[expose] public section

/-! An actual paired forward ancestry belongs to the fixed two-ended
catalogue. Dropping the switched head removes only a seed mark:
its physical triangle already supplies the initial tip of either arm. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

def forwardTip : Offer→List Offer→Offer
  | base,[] => base
  | _,T::rest => forwardTip T rest

theorem forwardTip_append (base : Offer) (A B : List Offer) :
    forwardTip base (A++B)=forwardTip (forwardTip base A) B := by
  induction A generalizing base with
  | nil => rfl
  | cons T A ih => exact ih T

theorem forwardLinks_append_single (base : Offer) (A : List Offer) (T : Offer)
    (h : forwardOrdinaryLinks base A)
    (hNext : ¬Disjoint (faceEdges (forwardTip base A)) (faceEdges T)) :
    forwardOrdinaryLinks base (A++[T]) := by
  induction A generalizing base with
  | nil => exact ⟨hNext,trivial⟩
  | cons U A ih =>
    exact ⟨h.1,ih U h.2 hNext⟩

def commonForwardPath (H : Finset Edge) (L : List (SharedDeleteMark Edge))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    List (Fin (actualActiveDeleteTrace (H,H) L).length) :=
  (actualActiveAncestry H L i).filter (fun j =>
    decide (((actualActiveDeleteTrace (H,H) L).get j).onLeft =
      ((actualActiveDeleteTrace (H,H) L).get j).onRight))

theorem actual_forward_common_path_links
    (H : Finset Edge) (L : List (SharedDeleteMark Edge)) (pivot : Offer)
    (lab : Fin (actualActiveDeleteTrace (H,H) L).length→Offer)
    (hPhys : ∀ i,faceEdges (lab i)=((actualActiveDeleteTrace (H,H) L).get i).faces)
    (hPivot : ∀ i,((actualActiveDeleteTrace (H,H) L).get i).onLeft ≠
      ((actualActiveDeleteTrace (H,H) L).get i).onRight → lab i=pivot)
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    forwardOrdinaryLinks pivot ((commonForwardPath H L i).map lab) ∧
    forwardTip pivot ((commonForwardPath H L i).map lab)=lab i := by
  cases hp : actualActiveParent H L i with
  | none =>
    have hFlag := (actual_active_parent_root_iff H L i).mp hp
    have hEmpty : commonForwardPath H L i=[] := by
      rw [commonForwardPath,actualActiveAncestry,hp]
      simp only [List.filter_cons,List.filter_nil,decide_eq_false_iff_not.mpr hFlag,Bool.false_eq_true,ite_false]
    rw [hEmpty]
    exact ⟨trivial,(hPivot i hFlag).symm⟩
  | some j =>
    have hFlag : ((actualActiveDeleteTrace (H,H) L).get i).onLeft =
        ((actualActiveDeleteTrace (H,H) L).get i).onRight := by
      apply Classical.byContradiction
      intro hN
      have he := (actual_active_parent_root_iff H L i).mpr hN
      exact (Option.some_ne_none j) (hp.symm.trans he)
    have hApp : commonForwardPath H L i=commonForwardPath H L j++[i] := by
      unfold commonForwardPath
      rw [actualActiveAncestry,hp,List.filter_append]
      simp only [List.filter_cons,List.filter_nil,decide_eq_true hFlag,ite_true]
    obtain ⟨hRel,hTip⟩ := actual_forward_common_path_links H L pivot lab hPhys hPivot j
    have hContact := (actual_active_parent_certificate H L i j hp).2
    rw [←hPhys j,←hPhys i,←hTip] at hContact
    rw [hApp,List.map_append,List.map_singleton]
    exact ⟨forwardLinks_append_single pivot _ _ hRel hContact,
      by rw [forwardTip_append]; rfl⟩
termination_by i.val
decreasing_by exact (actual_active_parent_certificate H L i j hp).1

theorem actual_forward_pair_word_in_fixed_catalogue
    (H : Finset Edge) (L : List (SharedDeleteMark Edge)) (pivot : Offer)
    (lab : Fin (actualActiveDeleteTrace (H,H) L).length→Offer)
    (hPhys : ∀ i,faceEdges (lab i)=((actualActiveDeleteTrace (H,H) L).get i).faces)
    (hPivot : ∀ i,((actualActiveDeleteTrace (H,H) L).get i).onLeft ≠
      ((actualActiveDeleteTrace (H,H) L).get i).onRight → lab i=pivot)
    (offers : Finset Offer) (hOffers : ∀ i,lab i∈offers)
    (prio : Offer→ℝ) (i j : Fin (actualActiveDeleteTrace (H,H) L).length) :
    ∃ word∈forwardWordChoices offers word.length (pivot,pivot),
      forwardLeftProjection word=(commonForwardPath H L i).map lab ∧
      forwardRightProjection word=(commonForwardPath H L j).map lab := by
  obtain ⟨S,A,B,hA,hB,_,_,_⟩ := actual_active_ancestry_exact_fork H L i j
  let f := fun a : Fin (actualActiveDeleteTrace (H,H) L).length =>
    decide (((actualActiveDeleteTrace (H,H) L).get a).onLeft =
      ((actualActiveDeleteTrace (H,H) L).get a).onRight)
  let stem := (S.filter f).map lab
  let left := (A.filter f).map lab
  let right := (B.filter f).map lab
  have hI : (commonForwardPath H L i).map lab=stem++left := by
    unfold commonForwardPath
    rw [hA,List.filter_append,List.map_append]
  have hJ : (commonForwardPath H L j).map lab=stem++right := by
    unfold commonForwardPath
    rw [hB,List.filter_append,List.map_append]
  have hCa (T : Offer) (hT : T∈stem++left) : T∈offers := by
    rw [←hI] at hT
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hT
    exact hOffers a
  have hCb (T : Offer) (hT : T∈stem++right) : T∈offers := by
    rw [←hJ] at hT
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hT
    exact hOffers a
  have ha := (actual_forward_common_path_links H L pivot lab hPhys hPivot i).1
  have hb := (actual_forward_common_path_links H L pivot lab hPhys hPivot j).1
  rw [hI] at ha
  rw [hJ] at hb
  let word := stem.map (Prod.mk .both)++forwardMergeArms prio left right
  refine ⟨word,forward_fork_word_in_catalogue offers prio pivot stem left right hCa hCb ha hb,?_,?_⟩
  · exact (forward_prefix_both_projections stem _).1.trans
      ((congrArg (stem++·) (forwardMergeArms_projections prio left right).1).trans hI.symm)
  · exact (forward_prefix_both_projections stem _).2.trans
      ((congrArg (stem++·) (forwardMergeArms_projections prio left right).2).trans hJ.symm)

theorem forward_word_length_le_projected_sum (w : List (ForwardArm×Offer)) :
    w.length≤(forwardLeftProjection w).length+(forwardRightProjection w).length := by
  induction w with
  | nil => simp [forwardLeftProjection,forwardRightProjection]
  | cons a w ih =>
    obtain ⟨arm,T⟩ := a
    cases arm <;> simp only [forwardLeftProjection,forwardRightProjection,List.length_cons] <;> omega

def forwardWordCharged (pivot : Offer) (w : List (ForwardArm×Offer)) : Finset (Edge×Edge) :=
  faceEdges (forwardTip pivot (forwardLeftProjection w)) ×ˢ
    faceEdges (forwardTip pivot (forwardRightProjection w))

theorem forwardWordCharged_card (pivot : Offer) (w : List (ForwardArm×Offer)) :
    (forwardWordCharged pivot w).card=9 := by simp [forwardWordCharged,faceEdges_card]

theorem actual_forward_ever_edge_pair_has_charged_word
    (H : Finset Edge) (L : List (SharedDeleteMark Edge)) (pivot : Offer)
    (lab : Fin (actualActiveDeleteTrace (H,H) L).length→Offer)
    (hPhys : ∀ i,faceEdges (lab i)=((actualActiveDeleteTrace (H,H) L).get i).faces)
    (hPivot : ∀ i,((actualActiveDeleteTrace (H,H) L).get i).onLeft ≠
      ((actualActiveDeleteTrace (H,H) L).get i).onRight → lab i=pivot)
    (offers : Finset Offer) (hOffers : ∀ i,lab i∈offers)
    (prio : Offer→ℝ) (D : ℕ)
    (hDepth : ∀ i,(commonForwardPath H L i).length≤D)
    (e f : Edge) (he : e∈usedDeleteFaces (actualActiveDeleteTrace (H,H) L))
    (hf : f∈usedDeleteFaces (actualActiveDeleteTrace (H,H) L)) :
    ∃ n≤2*D,∃ w∈forwardWordChoices offers n (pivot,pivot),(e,f)∈forwardWordCharged pivot w := by
  obtain ⟨A,hA,heA⟩ := (mem_used_delete_faces _ _).mp he
  obtain ⟨B,hB,hfB⟩ := (mem_used_delete_faces _ _).mp hf
  obtain ⟨i,hi,hAi⟩ := List.mem_iff_getElem.mp hA
  obtain ⟨j,hj,hBj⟩ := List.mem_iff_getElem.mp hB
  let u : Fin (actualActiveDeleteTrace (H,H) L).length := ⟨i,hi⟩
  let v : Fin (actualActiveDeleteTrace (H,H) L).length := ⟨j,hj⟩
  obtain ⟨w,hw,hL,hR⟩ := actual_forward_pair_word_in_fixed_catalogue H L pivot lab hPhys hPivot
    offers hOffers prio u v
  have htL := (actual_forward_common_path_links H L pivot lab hPhys hPivot u).2
  have htR := (actual_forward_common_path_links H L pivot lab hPhys hPivot v).2
  have hCap := forward_word_length_le_projected_sum w
  rw [hL,hR,List.length_map,List.length_map] at hCap
  refine ⟨w.length,hCap.trans ?_,w,hw,?_⟩
  · have hu := hDepth u
    have hv := hDepth v
    omega
  · apply Finset.mem_product.mpr
    rw [hL,hR,htL,htR,hPhys,hPhys]
    have hAX : (actualActiveDeleteTrace (H,H) L).get u=A := hAi
    have hBX : (actualActiveDeleteTrace (H,H) L).get v=B := hBj
    change e∈((actualActiveDeleteTrace (H,H) L).get u).faces ∧
      f∈((actualActiveDeleteTrace (H,H) L).get v).faces
    rw [hAX,hBX]
    exact ⟨heA,hfB⟩

end
end JSP960.TrueFourCycle
