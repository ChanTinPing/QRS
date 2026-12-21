module

public import TrueFourCycleBackwardPathChronology
@[expose] public section

/-! Two terminal backwards paths may split and rejoin more than once.
Their union is encoded in one increasing word, keeping equal physical
letters once with a .both flag. No fork-tree assumption is imposed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section

def forwardMergeDedup (p : Offer→ℝ) : List Offer→List Offer→List (ForwardArm×Offer)
  | [],B => B.map (Prod.mk .right)
  | a::A,[] => (a::A).map (Prod.mk .left)
  | a::A,b::B =>
    if p a<p b then (.left,a)::forwardMergeDedup p A (b::B)
    else if p b<p a then (.right,b)::forwardMergeDedup p (a::A) B
    else (.both,a)::forwardMergeDedup p A B
termination_by A B => A.length+B.length
decreasing_by all_goals simp <;> omega

theorem marked_all_left (L : List Offer) :
    forwardLeftProjection (L.map (Prod.mk .left))=L ∧
      forwardRightProjection (L.map (Prod.mk .left))=[] := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons T L ih => simp [forwardLeftProjection,forwardRightProjection,ih.1,ih.2]

theorem marked_all_right (L : List Offer) :
    forwardLeftProjection (L.map (Prod.mk .right))=[] ∧
      forwardRightProjection (L.map (Prod.mk .right))=L := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons T L ih => simp [forwardLeftProjection,forwardRightProjection,ih.1,ih.2]

set_option maxHeartbeats 1150000 in
theorem forward_merge_dedup_properties
    (p : Offer→ℝ) (A B : List Offer)
    (hA : A.Pairwise (fun a b => p a<p b)) (hB : B.Pairwise (fun a b => p a<p b))
    (hIdentify : ∀ a∈A,∀ b∈B,p a=p b → a=b) :
    let W := forwardMergeDedup p A B
    forwardLeftProjection W=A ∧ forwardRightProjection W=B ∧
      W.Pairwise (fun a b => p a.2<p b.2) := by
  intro W
  cases A with
  | nil =>
    rw [show W=B.map (Prod.mk .right) from by simp [W,forwardMergeDedup]]
    exact ⟨(marked_all_right B).1,(marked_all_right B).2,by simpa only [List.pairwise_map] using hB⟩
  | cons a A =>
    cases B with
    | nil =>
      rw [show W=(a::A).map (Prod.mk .left) from by simp [W,forwardMergeDedup]]
      exact ⟨(marked_all_left _).1,(marked_all_left _).2,by simpa only [List.pairwise_map] using hA⟩
    | cons b B =>
      have ha := List.pairwise_cons.mp hA
      have hb := List.pairwise_cons.mp hB
      dsimp only [W]
      rw [forwardMergeDedup]
      split
      next hab =>
        obtain ⟨hl,hr,hW⟩ := forward_merge_dedup_properties p A (b::B) ha.2 hB
          (fun x hx y hy => hIdentify x (List.mem_cons_of_mem _ hx) y hy)
        refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,hW⟩⟩
        · simp [forwardLeftProjection,hl]
        · exact hr
        · intro c hc
          have hI := forward_some_projection _ c hc
          rw [hl,hr] at hI
          rcases hI with h|h
          · exact ha.1 _ h
          · rcases List.mem_cons.mp h with he|hc
            · exact he.symm ▸ hab
            · exact hab.trans (hb.1 _ hc)
      next hab =>
        split
        next hba =>
          obtain ⟨hl,hr,hW⟩ := forward_merge_dedup_properties p (a::A) B hA hb.2
            (fun x hx y hy => hIdentify x hx y (List.mem_cons_of_mem _ hy))
          refine ⟨hl,?_,List.pairwise_cons.mpr ⟨?_,hW⟩⟩
          · simp [forwardRightProjection,hr]
          · intro c hc
            have hI := forward_some_projection _ c hc
            rw [hl,hr] at hI
            rcases hI with h|h
            · rcases List.mem_cons.mp h with he|hc
              · exact he.symm ▸ hba
              · exact hba.trans (ha.1 _ hc)
            · exact hb.1 _ h
        next hba =>
          have he := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
          have h := hIdentify a List.mem_cons_self b List.mem_cons_self he
          obtain ⟨hl,hr,hW⟩ := forward_merge_dedup_properties p A B ha.2 hb.2
            (fun x hx y hy => hIdentify x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
          refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,hW⟩⟩
          · simp [forwardLeftProjection,hl]
          · simp [forwardRightProjection,hr,h]
          · intro c hc
            have hI := forward_some_projection _ c hc
            rw [hl,hr] at hI
            rcases hI with h|hc
            · exact ha.1 _ h
            · exact he.trans_lt (hb.1 _ hc)
termination_by A.length+B.length
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_cons]
  all_goals omega

end
end JSP960.TrueFourCycle
