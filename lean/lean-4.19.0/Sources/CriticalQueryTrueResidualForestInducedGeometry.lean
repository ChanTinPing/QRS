module

public import CriticalQueryTrueResidualForestPhysicalInduced
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

def forestRootLabels : (t : ForestShape) → ForestLabeling X t → Finset X
  | .nil, _ => ∅
  | .cons _ s,(x,_,b) => insert x (forestRootLabels s b)

theorem forest_good_root_not_old (H : Finset X) (G : SimpleGraph X) (p : Option X)
    (S : Finset X) (x : X) (hx : x ∈ forestAllowed H G p)
    (hn : ¬forestLocalObstruction G p S x) : x∉S := by
  classical
  intro hs
  have h : x∉forestParentOld S p := fun hh=>hn ⟨x,hh,Or.inl rfl⟩
  cases p with
  | none => exact h hs
  | some z =>
    by_cases he : x=z
    · subst z
      exact G.loopless.irrefl x ((mem_filter.mp hx).2)
    · exact h (mem_erase.mpr ⟨he,hs⟩)

theorem forest_induced_labels_exact_card (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (S : Finset X) (a : ForestLabeling X t)
    (ha : a ∈ forestLabelings H G t p) (hn : ¬forestBad G t p S a) :
    Disjoint (forestLabelUsed t a) S ∧ (forestLabelUsed t a).card=t.mass := by
  induction t generalizing p S with
  | nil => simp [forestLabelUsed,ForestShape.mass]
  | cons c s hc hs =>
    rcases a with ⟨x,a,d⟩
    obtain ⟨hx,hca,hsa⟩ := (forest_labelings_mem_cons H G c s p x a d).mp ha
    have Hn : ¬(forestLocalObstruction G p S x ∨ forestBad G c (some x) (insert x S) a ∨
        forestBad G s p (insert x (S ∪ forestLabelUsed c a)) d) := hn
    have hx0 := forest_good_root_not_old H G p S x hx (fun h=>Hn (Or.inl h))
    obtain ⟨hC,hCC⟩ := hc (some x) (insert x S) a hca (fun h=>Hn (Or.inr (Or.inl h)))
    obtain ⟨hT,hTC⟩ := hs p (insert x (S ∪ forestLabelUsed c a)) d hsa (fun h=>Hn (Or.inr (Or.inr h)))
    have hcs : Disjoint (forestLabelUsed c a) (forestLabelUsed s d) := by
      rw [disjoint_left]
      exact fun y hy hz=>disjoint_left.mp hT hz (mem_insert_of_mem (mem_union_right _ hy))
    have hxc : x∉forestLabelUsed c a := fun hh=>disjoint_left.mp hC hh (mem_insert_self _ _)
    have hxs : x∉forestLabelUsed s d := fun hh=>disjoint_left.mp hT hh (mem_insert_self _ _)
    change Disjoint (insert x (forestLabelUsed c a ∪ forestLabelUsed s d)) S ∧
      (insert x (forestLabelUsed c a ∪ forestLabelUsed s d)).card=1+c.mass+s.mass
    constructor
    · rw [disjoint_left]
      intro y hy hz
      rcases mem_insert.mp hy with rfl|hy
      · exact hx0 hz
      rcases mem_union.mp hy with hy|hy
      · exact disjoint_left.mp hC hy (mem_insert_of_mem hz)
      · exact disjoint_left.mp hT hy (mem_insert_of_mem (mem_union_left _ hz))
    · rw [card_insert_of_notMem (fun h=> (mem_union.mp h).elim hxc hxs),card_union_of_disjoint hcs,hCC,hTC]
      omega

/-- The only retained links to the earlier roster go from the designated
parent to the immediate roots. No other cross edge can enter an induced map. -/
theorem forest_induced_old_edges (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (S : Finset X) (a : ForestLabeling X t)
    (ha : a ∈ forestLabelings H G t p) (hn : ¬forestBad G t p S a)
    (x z : X) (hx : x∈forestLabelUsed t a) (hz : z∈S) (he : G.Adj z x) :
    p=some z ∧ x ∈ forestRootLabels t a := by
  induction t generalizing p S with
  | nil => simp [forestLabelUsed] at hx
  | cons c s hc hs =>
    rcases a with ⟨y,a,d⟩
    obtain ⟨hy,hca,hsa⟩ := (forest_labelings_mem_cons H G c s p y a d).mp ha
    have Hn : ¬(forestLocalObstruction G p S y ∨ forestBad G c (some y) (insert y S) a ∨
      forestBad G s p (insert y (S ∪ forestLabelUsed c a)) d) := hn
    have hlocal : ¬forestLocalObstruction G p S y := fun h=>Hn (Or.inl h)
    have hy0 := forest_good_root_not_old H G p S y hy hlocal
    have hC := fun h=>Hn (Or.inr (Or.inl h))
    have hS := fun h=>Hn (Or.inr (Or.inr h))
    change x∈insert y (forestLabelUsed c a ∪ forestLabelUsed s d) at hx
    change p=some z ∧ x∈insert y (forestRootLabels s d)
    rcases mem_insert.mp hx with rfl|hh
    · refine ⟨?_,mem_insert_self _ _⟩
      by_contra hp
      have hOld : z ∈ forestParentOld S p := by
        cases p with
        | none => exact hz
        | some a =>
          exact mem_erase.mpr ⟨fun e=>hp (congrArg Option.some e.symm),hz⟩
      exact hlocal ⟨z,hOld,Or.inr he⟩
    rcases mem_union.mp hh with hh|hh
    · have hEq := (hc (some y) (insert y S) a hca hC hh (mem_insert_of_mem hz)).1
      exact (hy0 ((Option.some.inj hEq).symm ▸ hz)).elim
    · obtain ⟨heq,hr⟩ := hs p (insert y (S ∪ forestLabelUsed c a)) d hsa hS hh
        (mem_insert_of_mem (mem_union_left _ hz))
      exact ⟨heq,mem_insert_of_mem hr⟩

end
end JSP960.CriticalQuery.FixedSample
