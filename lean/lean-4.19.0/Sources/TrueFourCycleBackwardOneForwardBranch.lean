module

public import TrueFourCycleBackwardPathChronology
public import TrueFourCycleForwardDedupMerge
@[expose] public section

/-! Reverse an actual backward witness and omit the pivotal endpoint.
The resulting branch has certified contacts, true increasing common
times, and the precise final edge charged by its terminal tip. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem forwardOrdinaryLinks_iff_chain (pivot : Offer) (L : List Offer) :
    forwardOrdinaryLinks pivot L ↔
      (pivot::L).IsChain (fun a b => ¬Disjoint (faceEdges a) (faceEdges b)) := by
  induction L generalizing pivot with
  | nil => simp [forwardOrdinaryLinks]
  | cons a L ih =>
    rw [List.isChain_cons_cons]
    exact and_congr_right (fun _ => ih a)

theorem forward_tip_last_of_cons_reverse (pivot : Offer) (head : Offer) (tail : List Offer) :
    forwardTip pivot ((head::tail).reverse)=head := by
  rw [List.reverse_cons,forwardTip_append]
  rfl

theorem forward_tip_of_prefix_pivot_ignored (pivot : Offer) (L : List Offer) :
    forwardTip pivot (pivot::L)=forwardTip pivot L := rfl

set_option maxHeartbeats 1200000 in
theorem backward_path_yields_one_forward_branch
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (pivot : Offer) (k : ℕ)
    (l r : O→ℝ) (prio : Offer→ℝ) (t : ℝ)
    (hPrio : ∀ o,P.kind o≠pivot → l o=prio (P.kind o))
    (c : C) (e : Edge) (hFocus : (P.data c).focus={e})
    (path : List O)
    (h : PairedPivotPath (P.catalog ∘ P.next) P.kind pivot k l r t (P.catalog c) path) :
    ∃ A : List Offer,A.length≤k ∧
      forwardOrdinaryLinks pivot A ∧ A.Pairwise (fun x y => prio x<prio y) ∧
      e∈faceEdges (forwardTip pivot A) ∧
      (∀ T∈A,T∈os ∧ T≠pivot ∧ ∃ o∈path,P.kind o=T) := by
  classical
  let ordinary := path.filter (fun o => decide (P.kind o≠pivot))
  obtain ⟨hLen,hTime,_,endMark,hZ,hEnd⟩ :=
    paired_path_drop_pivot_order (P.catalog ∘ P.next) P.kind pivot k l r t (P.catalog c) path h
  let A := ordinary.reverse.map P.kind
  have hOrd := (paired_path_physical_neighbor_chain _ _ _ _ _ _ _ _ h)
  have hRev : (path.map P.kind).reverse=pivot::A := by
    rw [hEnd,List.map_append,List.reverse_append,List.map_singleton,List.reverse_singleton]
    change [P.kind endMark]++(ordinary.map P.kind).reverse=pivot::A
    simp only [A,List.map_reverse,hZ,List.singleton_append]
  have hChain : forwardOrdinaryLinks pivot A := by
    apply (forwardOrdinaryLinks_iff_chain pivot A).mpr
    rw [←hRev,List.isChain_reverse]
    exact hOrd.1.imp (fun _ _ hq => fun hD => hq hD.symm)
  have hStrict : A.Pairwise (fun u v => prio u<prio v) := by
    rw [show A=ordinary.reverse.map P.kind from rfl,List.pairwise_map,List.pairwise_reverse]
    apply hTime.imp_of_mem
    intro u v hu hv huv
    have hn (o : O) (ho : o∈ordinary) : P.kind o≠pivot :=
      of_decide_eq_true (List.mem_filter.mp ho).2
    rwa [←hPrio v (hn v hv),←hPrio u (hn u hu)]
  have hE : e∈faceEdges (forwardTip pivot A) := by
    cases hP : path with
    | nil => exact (paired_path_nil_false _ _ _ _ _ _ _ _ (hP ▸ h)).elim
    | cons y ys =>
      have hy := paired_path_head_mem _ _ _ _ _ _ _ _ _ _ (hP ▸ h)
      obtain ⟨f,hf,hyT⟩ := (P.sound c y hy).2.2
      have hEq : f=e := Finset.mem_singleton.mp (hFocus ▸ hf)
      have hTip : forwardTip pivot A=P.kind y := by
        rw [←forward_tip_of_prefix_pivot_ignored,←hRev,hP,List.map_cons,forward_tip_last_of_cons_reverse]
      rw [hTip,←hEq]
      exact mem_faceEdges.mpr hyT
  refine ⟨A,?_,hChain,hStrict,hE,?_⟩
  · change (ordinary.reverse.map P.kind).length≤k
    rw [List.length_map,List.length_reverse]
    exact hLen
  · intro T hT
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hT
    have ho' := List.mem_reverse.mp ho
    have hin := List.mem_of_mem_filter ho'
    exact ⟨hOrd.2 o hin,of_decide_eq_true (List.mem_filter.mp ho').2,o,hin,rfl⟩

end
end JSP960.TrueFourCycle
