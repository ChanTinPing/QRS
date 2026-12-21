module

public import BookJointSurvivalGeometry
@[expose] public section

/-!
# Ancestral closure of marked ordinary resources

A fixed finite parent forest encodes ordinary incidence ancestry. The
number of branches plus retained roots in the ancestor closure is at most
the number of marks; in particular long chains do not multiply the number
of cut positions.
-/

namespace JSP960.BookJointSurvival
open scoped BigOperators

structure ResourceForest (A : Type*) where
  nodes : Finset A
  parent : A → Option A
  depth : A → ℕ
  closed : ∀ x ∈ nodes, ∀ y, parent x = some y → y ∈ nodes
  depth_strict : ∀ x ∈ nodes, ∀ y, parent x = some y → depth y < depth x

def ResourceForest.step {A : Type*} (T : ResourceForest A) (x y : A) : Prop :=
  x ∈ T.nodes ∧ y ∈ T.nodes ∧ T.parent y = some x

noncomputable def ResourceForest.retain {A : Type*} (T : ResourceForest A) (marks : Finset A) :
    Finset A := by
  classical
  exact T.nodes.filter (fun x => ∃ y ∈ marks, Relation.ReflTransGen T.step x y)

noncomputable def children {A : Type*} (K : Finset A) (parent : A → Option A) (x : A) :
    Finset A := by
  classical
  exact K.filter (fun y => parent y = some x)

noncomputable def roots {A : Type*} (K : Finset A) (parent : A → Option A) :
    Finset A := by
  classical
  exact K.filter (fun x => parent x = none)

noncomputable def leaves {A : Type*} (K : Finset A) (parent : A → Option A) :
    Finset A := by
  classical
  exact K.filter (fun x => (children K parent x).card = 0)

noncomputable def branches {A : Type*} (K : Finset A) (parent : A → Option A) :
    Finset A := by
  classical
  exact K.filter (fun x => 2 ≤ (children K parent x).card)

theorem ResourceForest.retain_closed {A : Type*} (T : ResourceForest A) (marks : Finset A) :
    ∀ x ∈ T.retain marks, ∀ y, T.parent x = some y → y ∈ T.retain marks := by
  classical
  intro x hx y hParent
  obtain ⟨hx',m,hm,hRoute⟩ := Finset.mem_filter.mp hx
  have hy := T.closed x hx' y hParent
  exact Finset.mem_filter.mpr ⟨hy,m,hm,hRoute.head ⟨hy,hx',hParent⟩⟩

theorem ResourceForest.retained_leaves_marked {A : Type*} (T : ResourceForest A)
    (marks : Finset A) : leaves (T.retain marks) T.parent ⊆ marks := by
  classical
  intro x hx
  obtain ⟨hK,hLeaf⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,m,hm,hPath⟩ := Finset.mem_filter.mp hK
  rcases hPath.cases_head with hEq | ⟨y,hxy,hy⟩
  · simpa only [hEq] using hm
  · have hY : y ∈ T.retain marks := Finset.mem_filter.mpr ⟨hxy.2.1,m,hm,hy⟩
    have hYC : y ∈ children (T.retain marks) T.parent x :=
      Finset.mem_filter.mpr ⟨hY,hxy.2.2⟩
    have hP := Finset.card_pos.mpr ⟨y,hYC⟩
    omega

theorem sum_children_card_add_roots {A : Type*} (K : Finset A) (parent : A → Option A)
    (hClosed : ∀ x ∈ K, ∀ y, parent x = some y → y ∈ K) :
    (∑ x ∈ K, (children K parent x).card)+(roots K parent).card = K.card := by
  classical
  let L := K.image some
  have hL (x : A) (hx : x ∈ K) : parent x ∈ L ↔ ¬parent x = none := by
    cases hP : parent x with
    | none => simp [L]
    | some y =>
      have hy := hClosed x hx y hP
      simp [L, hy]
  have hSplit : (K.filter fun x => parent x ∈ L).card+(roots K parent).card = K.card := by
    rw [roots,Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib]
    have hK : K.card = ∑ _x ∈ K, 1 := by simp
    rw [hK]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases he : parent x = none
    · have hn : parent x ∉ L := fun hh => (hL x hx).mp hh he
      simp only [ite_eq_right hn,ite_eq_left he,zero_add]
    · have hh := (hL x hx).mpr he
      simp only [ite_eq_left hh,ite_eq_right he,add_zero]
  rw [← hSplit,← Finset.sum_card_fiberwise_eq_card_filter K L parent]
  congr 1
  unfold children
  rw [show L = K.image some by rfl,Finset.sum_image]
  intro x _ y _ h
  exact Option.some.inj h

theorem branching_roots_le_leaves {A : Type*} (K : Finset A) (parent : A → Option A)
    (hClosed : ∀ x ∈ K, ∀ y, parent x = some y → y ∈ K) :
    (branches K parent).card+(roots K parent).card ≤ (leaves K parent).card := by
  classical
  have h1 : K.card+(branches K parent).card ≤
      (∑ x ∈ K, (children K parent x).card)+(leaves K parent).card := by
    simp only [branches,leaves,Finset.card_filter,← Finset.sum_add_distrib]
    have hK : K.card = ∑ _x ∈ K, 1 := by simp
    rw [hK,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases h0 : (children K parent x).card = 0
    · simp [h0]
    · by_cases h2 : 2 ≤ (children K parent x).card
      · simp [h0,h2]
      · simp [h0,h2,Nat.one_le_iff_ne_zero]
  have h2 := sum_children_card_add_roots K parent hClosed
  omega

noncomputable def ResourceForest.cutpoints {A : Type*} (T : ResourceForest A) (marks : Finset A) :
    Finset A := by
  classical
  exact (marks ∪ roots (T.retain marks) T.parent) ∪ branches (T.retain marks) T.parent

/-- The marked, root and branching positions delimit the timed chains.
(The inequality does not count repeated traversals of the same chain.) -/
theorem ResourceForest.cutpoints_card_le {A : Type*} (T : ResourceForest A) (marks : Finset A) :
    (T.cutpoints marks).card ≤ 2*marks.card := by
  classical
  have hBR := branching_roots_le_leaves (T.retain marks) T.parent (T.retain_closed marks)
  have hLM := Finset.card_le_card (T.retained_leaves_marked marks)
  rcases T with ⟨nodes,parent,depth,closed,strict⟩
  unfold ResourceForest.cutpoints
  calc
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le ..) _
    _ ≤ _ := by omega

end JSP960.BookJointSurvival

