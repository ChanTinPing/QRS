module

public import TrueFourCycleForwardActualWord
@[expose] public section

/-! An actual two-arm fork can be encoded as one strictly chronological
word. Chronology is preserved by the exact interleaving, not imposed
by selecting a favorable future event after constructing the code. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

theorem forward_merge_has_strict_priorities (prio : Offer→ℝ) (A B : List Offer)
    (hA : A.Pairwise (fun a b => prio a<prio b))
    (hB : B.Pairwise (fun a b => prio a<prio b))
    (hCross : ∀ a∈A,∀ b∈B,prio a≠prio b) :
    (forwardMergeArms prio A B).Pairwise (fun a b => prio a.2<prio b.2) := by
  cases A with
  | nil => simpa [forwardMergeArms,List.pairwise_map] using hB
  | cons a A =>
    cases B with
    | nil => simpa [forwardMergeArms,List.pairwise_map] using hA
    | cons b B =>
      rw [forwardMergeArms]
      split
      next hab =>
        refine List.pairwise_cons.mpr ⟨?_,?_⟩
        · intro z hz
          rcases forwardMergeArms_label_mem prio A (b::B) z hz with h|h
          · exact (List.pairwise_cons.mp hA).1 _ h
          · rcases List.mem_cons.mp h with h|h
            · exact h ▸ hab
            · exact hab.trans ((List.pairwise_cons.mp hB).1 _ h)
        · exact forward_merge_has_strict_priorities prio A (b::B)
            (List.pairwise_cons.mp hA).2 hB (fun u hu v hv => hCross u (List.mem_cons_of_mem _ hu) v hv)
      next hab =>
        have hba : prio b<prio a := lt_of_le_of_ne (le_of_not_gt hab)
          (hCross a List.mem_cons_self b List.mem_cons_self).symm
        refine List.pairwise_cons.mpr ⟨?_,?_⟩
        · intro z hz
          rcases forwardMergeArms_label_mem prio (a::A) B z hz with h|h
          · rcases List.mem_cons.mp h with h|h
            · exact h ▸ hba
            · exact hba.trans ((List.pairwise_cons.mp hA).1 _ h)
          · exact (List.pairwise_cons.mp hB).1 _ h
        · exact forward_merge_has_strict_priorities prio (a::A) B
            hA (List.pairwise_cons.mp hB).2 (fun u hu v hv => hCross u hu v (List.mem_cons_of_mem _ hv))
termination_by A.length+B.length
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons]
  all_goals omega

set_option maxHeartbeats 1350000 in
theorem actual_forward_chronological_word
    (H : Finset Edge) (L : List (SharedDeleteMark Edge)) (pivot : Offer)
    (lab : Fin (actualActiveDeleteTrace (H,H) L).length→Offer)
    (hPhys : ∀ i,faceEdges (lab i)=((actualActiveDeleteTrace (H,H) L).get i).faces)
    (hPivot : ∀ i,((actualActiveDeleteTrace (H,H) L).get i).onLeft ≠
      ((actualActiveDeleteTrace (H,H) L).get i).onRight → lab i=pivot)
    (offers : Finset Offer) (hOffers : ∀ i,lab i∈offers)
    (prio : Offer→ℝ) (u v : Fin (actualActiveDeleteTrace (H,H) L).length)
    (hChron : ∀ i j,i < j →
      ((actualActiveDeleteTrace (H,H) L).get i).onLeft=((actualActiveDeleteTrace (H,H) L).get i).onRight →
      ((actualActiveDeleteTrace (H,H) L).get j).onLeft=((actualActiveDeleteTrace (H,H) L).get j).onRight →
      prio (lab i)<prio (lab j))
    (hAway : ∀ i,((actualActiveDeleteTrace (H,H) L).get i).onLeft =
      ((actualActiveDeleteTrace (H,H) L).get i).onRight → lab i≠pivot) :
    ∃ w∈forwardWordChoices offers w.length (pivot,pivot),
      forwardLeftProjection w=(commonForwardPath H L u).map lab ∧
      forwardRightProjection w=(commonForwardPath H L v).map lab ∧
      (w.map Prod.snd).Nodup ∧
      w.Pairwise (fun a b => prio a.2<prio b.2) ∧
      (∀ a∈w,∃ i,lab i=a.2 ∧
        ((actualActiveDeleteTrace (H,H) L).get i).onLeft =
        ((actualActiveDeleteTrace (H,H) L).get i).onRight) ∧
      (∀ a∈w,a.2≠pivot) := by
  classical
  let I := Fin (actualActiveDeleteTrace (H,H) L).length
  let common (i : I) := ((actualActiveDeleteTrace (H,H) L).get i).onLeft =
    ((actualActiveDeleteTrace (H,H) L).get i).onRight
  obtain ⟨S,A,B,hA,hB,_,_,hDis⟩ := actual_active_ancestry_exact_fork H L u v
  let f := fun i : I => decide (common i)
  let stem := (S.filter f).map lab
  let left := (A.filter f).map lab
  let right := (B.filter f).map lab
  let word := stem.map (Prod.mk .both)++forwardMergeArms prio left right
  have hU : (commonForwardPath H L u).map lab=stem++left := by
    unfold commonForwardPath
    rw [hA,List.filter_append,List.map_append]
  have hV : (commonForwardPath H L v).map lab=stem++right := by
    unfold commonForwardPath
    rw [hB,List.filter_append,List.map_append]
  have hChain (X : List I) (hX : X.Pairwise (· < ·)) :
      ((X.filter f).map lab).Pairwise (fun a b => prio a<prio b) := by
    rw [List.pairwise_map,List.pairwise_iff_get]
    intro i j hij
    have hLT := List.pairwise_iff_get.mp (hX.sublist List.filter_sublist) i j hij
    have hM (t : Fin (X.filter f).length) : common ((X.filter f).get t) :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem (X.filter f) t)).2
    exact hChron _ _ hLT (hM i) (hM j)
  have hMember (X : List I) (T : Offer) (h : T∈(X.filter f).map lab) :
      ∃ i∈X,lab i=T ∧ common i := by
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    exact ⟨i,List.mem_of_mem_filter hi,he,of_decide_eq_true (List.mem_filter.mp hi).2⟩
  have hL : (stem++left).Pairwise (fun a b => prio a<prio b) := by
    have hh := (actualActiveAncestry_strict H L u).1
    rw [hA] at hh
    have hS := hChain (S++A) hh
    simpa only [List.filter_append,List.map_append] using hS
  have hR : (stem++right).Pairwise (fun a b => prio a<prio b) := by
    have hh := (actualActiveAncestry_strict H L v).1
    rw [hB] at hh
    have hS := hChain (S++B) hh
    simpa only [List.filter_append,List.map_append] using hS
  have hCross (a : Offer) (ha : a∈left) (b : Offer) (hb : b∈right) : prio a≠prio b := by
    obtain ⟨i,hi,rfl,hI⟩ := hMember A a ha
    obtain ⟨j,hj,rfl,hJ⟩ := hMember B b hb
    rcases lt_trichotomy i j with h|rfl|h
    · exact (hChron i j h hI hJ).ne
    · exact (List.disjoint_left.mp hDis hi hj).elim
    · exact (hChron j i h hJ hI).ne.symm
  have hW : word.Pairwise (fun a b => prio a.2<prio b.2) := by
    apply List.pairwise_append.mpr
    refine ⟨?_,forward_merge_has_strict_priorities prio left right
      (List.pairwise_append.mp hL).2.1 (List.pairwise_append.mp hR).2.1 hCross,?_⟩
    · simpa only [List.pairwise_map] using (List.pairwise_append.mp hL).1
    · intro x hx y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      rcases forwardMergeArms_label_mem _ _ _ _ hy with h|h
      · exact (List.pairwise_append.mp hL).2.2 _ hz _ h
      · exact (List.pairwise_append.mp hR).2.2 _ hz _ h
  have hWL : forwardLeftProjection word=(commonForwardPath H L u).map lab := by
    dsimp only [word]
    exact (forward_prefix_both_projections stem _).1.trans
      ((congrArg (stem++·) (forwardMergeArms_projections prio left right).1).trans hU.symm)
  have hWR : forwardRightProjection word=(commonForwardPath H L v).map lab := by
    dsimp only [word]
    exact (forward_prefix_both_projections stem _).2.trans
      ((congrArg (stem++·) (forwardMergeArms_projections prio left right).2).trans hV.symm)
  have hM (a : ForwardArm×Offer) (h : a∈word) : ∃ i,lab i=a.2 ∧ common i := by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,_,hi,hC⟩ := hMember S z hz
      exact ⟨i,hi,hC⟩
    · rcases forwardMergeArms_label_mem _ _ _ _ h with h|h
      · obtain ⟨i,_,hi,hC⟩ := hMember A a.2 h
        exact ⟨i,hi,hC⟩
      · obtain ⟨i,_,hi,hC⟩ := hMember B a.2 h
        exact ⟨i,hi,hC⟩
  refine ⟨word,?_,hWL,hWR,?_,hW,hM,fun a ha => ?_⟩
  · apply forwardWordChoices_of_projection_chains
    · intro a ha
      obtain ⟨i,hi,_⟩ := hM a ha
      exact hi ▸ hOffers i
    · rw [hWL]
      exact (actual_forward_common_path_links H L pivot lab hPhys hPivot u).1
    · rw [hWR]
      exact (actual_forward_common_path_links H L pivot lab hPhys hPivot v).1
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact hW.imp (fun h => fun he => lt_irrefl _ (he ▸ h))
  · obtain ⟨i,hi,hc⟩ := hM a ha
    rw [←hi]
    exact hAway i hc

end
end JSP960.TrueFourCycle
