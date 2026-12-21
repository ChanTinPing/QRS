module

public import CriticalQueryTrueResidualForestPositionsExact
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem forest_label_used_positions (t : ForestShape) (a : ForestLabeling X t) (x : X) :
    x∈forestLabelUsed t a ↔ ∃ i,forestPosLabel t a i=x := by
  induction t with
  | nil =>
    constructor
    · simp [forestLabelUsed]
    · rintro ⟨p,h⟩
      exact nomatch p
  | cons c s hc hs =>
    rcases a with ⟨y,a,d⟩
    constructor
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨Sum.inl (),rfl⟩
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨i,hi⟩ := (hc a).mp hx
        exact ⟨Sum.inr (Sum.inl i),hi⟩
      · obtain ⟨i,hi⟩ := (hs d).mp hx
        exact ⟨Sum.inr (Sum.inr i),hi⟩
    · rintro ⟨i,hi⟩
      exact hi ▸ forest_position_occurs (.cons c s) (y,a,d) i

theorem forest_position_adj_symm (t : ForestShape) (i j : ForestPosition t) :
    forestPosAdj t i j ↔ forestPosAdj t j i := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with i|(i|i) <;> rcases j with j|(j|j)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hc i j
    · rfl
    · rfl
    · rfl
    · exact hs i j

omit [DecidableEq X] in
theorem forest_legal_map_preserves_edges (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (a : ForestLabeling X t) (ha : a∈forestLabelings H G t p)
    (i j : ForestPosition t) (hij : forestPosAdj t i j) :
    G.Adj (forestPosLabel t a i) (forestPosLabel t a j) := by
  induction t generalizing p with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases a with ⟨x,a,d⟩
    obtain ⟨hx,hca,hsa⟩ := (forest_labelings_mem_cons H G c s p x a d).mp ha
    rcases i with i|(i|i) <;> rcases j with j|(j|j)
    · exact False.elim hij
    · exact forest_position_root_edge H G c a x hca j hij
    · exact False.elim hij
    · exact (forest_position_root_edge H G c a x hca i hij).symm
    · exact hc (some x) a hca i j hij
    · exact False.elim hij
    · exact False.elim hij
    · exact False.elim hij
    · exact hs p d hsa i j hij

/-- Converse for the first-obstruction test. A truly induced copy with
no forbidden links to earlier labels is accepted by its literal preorder. -/
theorem forest_induced_no_bad (G : SimpleGraph X) (t : ForestShape) (p : Option X)
    (S : Finset X) (a : ForestLabeling X t)
    (hi : Function.Injective (forestPosLabel t a))
    (hAdj : ∀ i j,G.Adj (forestPosLabel t a i) (forestPosLabel t a j) ↔ forestPosAdj t i j)
    (hOld : ∀ i,forestPosLabel t a i∉S)
    (hCross : ∀ i z,z∈S → G.Adj z (forestPosLabel t a i) → p=some z ∧ forestPosRoot t i) :
    ¬forestBad G t p S a := by
  induction t generalizing p S with
  | nil => simp [forestBad]
  | cons c s hc hs =>
    rcases a with ⟨x,a,d⟩
    let l : ForestPosition c→ForestPosition (.cons c s) := fun i=>Sum.inr (Sum.inl i)
    let r : ForestPosition s→ForestPosition (.cons c s) := fun j=>Sum.inr (Sum.inr j)
    let o : ForestPosition (.cons c s) := Sum.inl ()
    have h0 : ¬forestLocalObstruction G p S x := by
      rintro ⟨z,hz,hz1|hz2⟩
      · have hz' : z∈S := by
          cases p with
          | none => exact hz
          | some y => exact mem_of_mem_erase hz
        exact hOld o (hz1.symm ▸ hz')
      · have hz' : z∈S := by
          cases p with
          | none => exact hz
          | some y => exact mem_of_mem_erase hz
        have hp' := (hCross o z hz' hz2).1
        rw [hp'] at hz
        exact not_mem_erase _ _ hz
    have hC : ¬forestBad G c (some x) (insert x S) a := by
      apply hc (some x) (insert x S) a
      · intro i j h
        have he : l i=l j := hi h
        exact Sum.inl.inj (Sum.inr.inj he)
      · exact fun i j=>hAdj (l i) (l j)
      · intro i he
        rcases mem_insert.mp he with he|he
        · have hh : l i=o := hi he
          exact Sum.noConfusion hh
        · exact hOld (l i) he
      · intro i z hz h
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨rfl,(hAdj o (l i)).mp h⟩
        · exact False.elim (hCross (l i) z hz h).2
    have hS : ¬forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d := by
      apply hs p (insert x (S ∪ forestLabelUsed c a)) d
      · intro i j h
        have he : r i=r j := hi h
        exact Sum.inr.inj (Sum.inr.inj he)
      · exact fun i j=>hAdj (r i) (r j)
      · intro i he
        rcases mem_insert.mp he with he|he
        · have hh : r i=o := hi he
          exact Sum.noConfusion hh
        rcases mem_union.mp he with he|he
        · exact hOld (r i) he
        · obtain ⟨j,hj⟩ := (forest_label_used_positions c a (forestPosLabel s d i)).mp he
          have hh : l j=r i := hi hj
          exact Sum.noConfusion (Sum.inr.inj hh)
      · intro i z hz h
        rcases mem_insert.mp hz with rfl|hz
        · exact False.elim ((hAdj o (r i)).mp h)
        rcases mem_union.mp hz with hz|hz
        · exact hCross (r i) z hz h
        · obtain ⟨j,hj⟩ := (forest_label_used_positions c a z).mp hz
          rw [←hj] at h
          exact False.elim ((hAdj (l j) (r i)).mp h)
    exact fun hn=>(show ¬(forestLocalObstruction G p S x ∨
      forestBad G c (some x) (insert x S) a ∨ forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d)
      from fun ho=>ho.elim h0 (fun h=>h.elim hC hS)) hn

end
end JSP960.CriticalQuery.FixedSample
