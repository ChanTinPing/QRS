module

public import BookJointSurvivalRepairSupport
@[expose] public section

/-! The selected ancestry splits into true ordered chains. Index their
edges by the lower resource and cut whenever its *parent* is marked,
a branch or a retained root. Every resulting component is a path, and
each component consumes a distinct terminal cutpoint. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def ResourceForest.chainNodes {A : Type*} (T : ResourceForest A)
    (marks : Finset A) : Finset A := by
  classical
  exact (T.retain marks).filter (fun x => T.parent x ≠ none)

noncomputable def ResourceForest.chainUp {A : Type*} (T : ResourceForest A)
    (marks : Finset A) (x : A) : Option A := by
  classical
  exact (T.parent x).filter (fun p => decide (p ∉ T.cutpoints marks))

theorem ResourceForest.chainUp_iff {A : Type*} (T : ResourceForest A)
    (marks : Finset A) (x p : A) :
    T.chainUp marks x = some p ↔ T.parent x = some p ∧ p ∉ T.cutpoints marks := by
  classical
  cases h : T.parent x with
  | none => simp [ResourceForest.chainUp,h]
  | some q =>
    by_cases hh : q ∈ T.cutpoints marks
    · simp [ResourceForest.chainUp,h,show ¬(q = p ∧ p ∉ T.cutpoints marks) by rintro ⟨rfl,hn⟩; exact hn hh]
    · simp [ResourceForest.chainUp,h,show (q = p ∧ p ∉ T.cutpoints marks) ↔ q = p by
        constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl,hh⟩]

theorem ResourceForest.mem_chainNodes_iff {A : Type*} (T : ResourceForest A)
    (marks : Finset A) (x : A) :
    x ∈ T.chainNodes marks ↔ x ∈ T.retain marks ∧ T.parent x ≠ none := by
  classical
  simp [ResourceForest.chainNodes]

theorem ResourceForest.root_or_branch_cutpoint {A : Type*} (T : ResourceForest A)
    {marks : Finset A} {x : A} (hx : x ∈ T.retain marks) (hn : x ∉ T.cutpoints marks) :
    T.parent x ≠ none ∧ (children (T.retain marks) T.parent x).card = 1 := by
  classical
  have hNotM : x ∉ marks := by
    intro h
    apply hn
    exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hNotR : x ∉ roots (T.retain marks) T.parent :=
    fun h => hn (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hNotB : x ∉ branches (T.retain marks) T.parent :=
    fun h => hn (Finset.mem_union_right _ h)
  have hP : T.parent x ≠ none := by
    intro h
    apply hNotR
    simp [roots,hx,h]
  have hL : (children (T.retain marks) T.parent x).card ≠ 0 := by
    intro h0
    apply hNotM
    apply T.retained_leaves_marked marks
    simp only [leaves,Finset.mem_filter]
    exact ⟨hx,h0⟩
  have hC : ¬ 2 ≤ (children (T.retain marks) T.parent x).card := by
    intro h
    apply hNotB
    simp [branches,hx,h]
  exact ⟨hP,by omega⟩

noncomputable def ResourceForest.chainForest {A : Type*} (T : ResourceForest A)
    (marks : Finset A) : ResourceForest A := {
  nodes := T.chainNodes marks
  parent := T.chainUp marks
  depth := T.depth
  closed := fun x hx y h => by
    obtain ⟨hRet,_⟩ := (T.mem_chainNodes_iff marks x).mp hx
    obtain ⟨hPar,hCut⟩ := (T.chainUp_iff marks x y).mp h
    have hy := T.retain_closed marks x hRet y hPar
    exact (T.mem_chainNodes_iff marks y).mpr ⟨hy,(T.root_or_branch_cutpoint hy hCut).1⟩
  depth_strict := fun x hx y h => by
    classical
    have h0 := ((T.mem_chainNodes_iff marks x).mp hx).1
    have h1 := (Finset.mem_filter.mp h0).1
    exact T.depth_strict x h1 y ((T.chainUp_iff marks x y).mp h).1
}

open scoped Classical in
theorem ResourceForest.chain_children_eq {A : Type*} (T : ResourceForest A)
    (marks : Finset A) (x : A) :
    children (T.chainNodes marks) (T.chainUp marks) x =
      if x ∈ T.cutpoints marks then ∅ else children (T.retain marks) T.parent x := by
  classical
  ext y
  by_cases h : x ∈ T.cutpoints marks
  · simp [children,T.chainUp_iff,h]
  · rw [ite_eq_right h]
    simp only [children,Finset.mem_filter,T.chainUp_iff,T.mem_chainNodes_iff, h,
      not_false_eq_true,and_true]
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,by simp [hh.2]⟩,hh.2⟩⟩

theorem ResourceForest.chain_degree_at_most_one {A : Type*} (T : ResourceForest A)
    (marks : Finset A) {x : A} (hx : x ∈ (T.chainForest marks).nodes) :
    (children (T.chainForest marks).nodes (T.chainForest marks).parent x).card ≤ 1 := by
  classical
  change (children (T.chainNodes marks) (T.chainUp marks) x).card ≤ 1
  rw [T.chain_children_eq]
  by_cases h : x ∈ T.cutpoints marks
  · simp [h]
  · have hx' := ((T.mem_chainNodes_iff marks x).mp hx).1
    rw [ite_eq_right h,(T.root_or_branch_cutpoint hx' h).2]

theorem ResourceForest.chain_leaves_cutpoints {A : Type*} (T : ResourceForest A)
    (marks : Finset A) :
    leaves (T.chainForest marks).nodes (T.chainForest marks).parent ⊆ T.cutpoints marks := by
  classical
  intro x hx
  by_contra hN
  have hX := (Finset.mem_filter.mp hx).1
  have hZ := (Finset.mem_filter.mp hx).2
  change (children (T.chainNodes marks) (T.chainUp marks) x).card = 0 at hZ
  have hR := ((T.mem_chainNodes_iff marks x).mp hX).1
  rw [T.chain_children_eq,ite_eq_right hN,(T.root_or_branch_cutpoint hR hN).2] at hZ
  omega

theorem ResourceForest.chain_count_le_cutpoints {A : Type*} (T : ResourceForest A)
    (marks : Finset A) :
    (roots (T.chainForest marks).nodes (T.chainForest marks).parent).card ≤
      (T.cutpoints marks).card := by
  let U := T.chainForest marks
  have h := branching_roots_le_leaves U.nodes U.parent U.closed
  have hm := Finset.card_le_card (T.chain_leaves_cutpoints marks)
  exact (Nat.le_add_left _ _).trans (h.trans hm)

theorem BirthLog.actual_repair_chain_count {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (a : ℕ)
    (hSparse : ∀ U, (within U L.seed).card ≤ a*U.card) :
    let M := L.repairMarks offers
    let T := L.asResourceForest.chainForest M
    (roots T.nodes T.parent).card ≤ (4*a+24)*L.extra.card := by
  exact (L.asResourceForest.chain_count_le_cutpoints _).trans
    (L.repair_cutpoints_card offers a hSparse)

end JSP960.BookJointSurvival
