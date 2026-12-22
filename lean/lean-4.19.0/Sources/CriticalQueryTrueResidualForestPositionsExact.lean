module

public import CriticalQueryTrueResidualForestPositions
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

theorem forest_good_label_injective (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (S : Finset X) (a : ForestLabeling X t)
    (ha : a∈forestLabelings H G t p) (hn : ¬forestBad G t p S a) :
    Function.Injective (forestPosLabel t a) := by
  induction t generalizing p S with
  | nil => intro r; exact nomatch r
  | cons c s hc hs =>
    rcases a with ⟨x,a,d⟩
    obtain ⟨hx,hca,hsa⟩ := (forest_labelings_mem_cons H G c s p x a d).mp ha
    have Hn : ¬(forestLocalObstruction G p S x ∨ forestBad G c (some x) (insert x S) a ∨
        forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d) := hn
    have hnC : ¬forestBad G c (some x) (insert x S) a := fun h=>Hn (Or.inr (Or.inl h))
    have hnS : ¬forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d := fun h=>Hn (Or.inr (Or.inr h))
    have hC := (forest_induced_labels_exact_card H G c (some x) (insert x S) a hca hnC).1
    have hT := (forest_induced_labels_exact_card H G s p (insert x (S ∪ forestLabelUsed c a)) d hsa hnS).1
    have hcx : ∀ v,forestPosLabel c a v≠x := by
      intro v hv
      exact disjoint_left.mp hC (forest_position_occurs c a v) (hv.symm ▸ mem_insert_self _ _)
    have hsx : ∀ v,forestPosLabel s d v≠x := by
      intro v hv
      exact disjoint_left.mp hT (forest_position_occurs s d v) (hv.symm ▸ mem_insert_self _ _)
    have hcs : ∀ v w,forestPosLabel c a v≠forestPosLabel s d w := by
      intro v w hv
      apply disjoint_left.mp hT (forest_position_occurs s d w)
      exact mem_insert_of_mem (mem_union_right _ (hv ▸ forest_position_occurs c a v))
    intro i j hij
    rcases i with i|(i|i) <;> rcases j with j|(j|j)
    · cases i; cases j; rfl
    · exact (hcx j hij.symm).elim
    · exact (hsx j hij.symm).elim
    · exact (hcx i hij).elim
    · exact congrArg (fun k=>Sum.inr (Sum.inl k)) (hc (some x) (insert x S) a hca hnC hij)
    · exact (hcs i j hij).elim
    · exact (hsx i hij).elim
    · exact (hcs j i hij.symm).elim
    · exact congrArg (fun k=>Sum.inr (Sum.inr k)) (hs p (insert x (S ∪ forestLabelUsed c a)) d hsa hnS hij)

/-- The retained maps really are induced copies of the ordered forest,
not merely collision-free hom maps. -/
theorem forest_good_label_adjacency (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (S : Finset X) (a : ForestLabeling X t)
    (ha : a∈forestLabelings H G t p) (hn : ¬forestBad G t p S a)
    (hp : p.elim True (fun x=>x∈S))
    (i j : ForestPosition t) :
    G.Adj (forestPosLabel t a i) (forestPosLabel t a j) ↔ forestPosAdj t i j := by
  induction t generalizing p S with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases a with ⟨x,a,d⟩
    obtain ⟨hx,hca,hsa⟩ := (forest_labelings_mem_cons H G c s p x a d).mp ha
    have Hn : ¬(forestLocalObstruction G p S x ∨ forestBad G c (some x) (insert x S) a ∨
        forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d) := hn
    have hx0 := forest_good_root_not_old H G p S x hx (fun h=>Hn (Or.inl h))
    have hnC : ¬forestBad G c (some x) (insert x S) a := fun h=>Hn (Or.inr (Or.inl h))
    have hnS : ¬forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d := fun h=>Hn (Or.inr (Or.inr h))
    have hpS : p.elim True (fun y=>y∈insert x (S ∪ forestLabelUsed c a)) := by
      cases p with
      | none => trivial
      | some z => exact mem_insert_of_mem (mem_union_left _ hp)
    have hC := (forest_induced_labels_exact_card H G c (some x) (insert x S) a hca hnC).1
    have hposC : ∀ v, G.Adj x (forestPosLabel c a v) ↔ forestPosRoot c v := by
      intro v
      constructor
      · intro h
        have hr := (forest_induced_old_edges H G c (some x) (insert x S) a hca hnC _ _
          (forest_position_occurs c a v) (mem_insert_self _ _) h).2
        obtain ⟨q,hq,he⟩ := (forest_position_root_image c a (forestPosLabel c a v)).mp hr
        have hI := forest_good_label_injective H G c (some x) (insert x S) a hca hnC
        exact (hI he) ▸ hq
      · exact forest_position_root_edge H G c a x hca v
    have hposS : ∀ v, ¬G.Adj x (forestPosLabel s d v) := by
      intro v hv
      have he := (forest_induced_old_edges H G s p (insert x (S ∪ forestLabelUsed c a)) d hsa hnS _ _
        (forest_position_occurs s d v) (mem_insert_self _ _) hv).1
      exact hx0 (by simpa [he] using hp)
    have hposCS : ∀ u v, ¬G.Adj (forestPosLabel c a u) (forestPosLabel s d v) := by
      intro u v huv
      have hu := forest_position_occurs c a u
      have he := (forest_induced_old_edges H G s p (insert x (S ∪ forestLabelUsed c a)) d hsa hnS _ _
        (forest_position_occurs s d v) (mem_insert_of_mem (mem_union_right _ hu)) huv).1
      exact disjoint_left.mp hC hu (mem_insert_of_mem (by simpa [he] using hp))
    rcases i with i|(i|i) <;> rcases j with j|(j|j)
    · exact iff_false_intro (G.loopless.irrefl x)
    · exact hposC j
    · exact iff_false_intro (hposS j)
    · exact ⟨fun h=>(hposC i).mp h.symm,fun h=>((hposC i).mpr h).symm⟩
    · exact hc (some x) (insert x S) a hca hnC (mem_insert_self _ _) i j
    · exact iff_false_intro (hposCS i j)
    · exact iff_false_intro (fun h=>hposS i h.symm)
    · exact iff_false_intro (fun h=>hposCS j i h.symm)
    · exact hs p (insert x (S ∪ forestLabelUsed c a)) d hsa hnS hpS i j

end
end JSP960.CriticalQuery.FixedSample
