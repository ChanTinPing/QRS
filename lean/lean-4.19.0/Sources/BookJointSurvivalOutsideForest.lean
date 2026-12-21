module

public import BookJointSurvivalForest
@[expose] public section

/-!
Deleting the selected ancestral core leaves genuine disjoint ordinary
branches: every off-core resource has a unique first exit from its
outside parent chain.
-/

namespace JSP960.BookJointSurvival
open Set

def ResourceForest.upOutside {A : Type*} (T : ResourceForest A) (core : Finset A) (x y : A) :
    Prop :=
  x ∈ T.nodes ∧ y ∈ T.nodes ∧ x ∉ core ∧ y ∉ core ∧ T.parent x = some y

def ResourceForest.outsideRoot {A : Type*} (T : ResourceForest A) (core : Finset A) (x : A) :
    Prop :=
  x ∈ T.nodes ∧ x ∉ core ∧ ∀ y, ¬T.upOutside core x y

def ResourceForest.outsideBasin {A : Type*} (T : ResourceForest A) (core : Finset A) (root : A) :
    Set A :=
  {x | x ∈ T.nodes ∧ x ∉ core ∧ Relation.ReflTransGen (T.upOutside core) x root}

theorem ResourceForest.upOutside_deterministic {A : Type*} (T : ResourceForest A)
    (core : Finset A) {x y z : A} (hy : T.upOutside core x y) (hz : T.upOutside core x z) :
    y = z := Option.some.inj (hy.2.2.2.2.symm.trans hz.2.2.2.2)

theorem ResourceForest.outside_root_exists {A : Type*} (T : ResourceForest A)
    (core : Finset A) (x : A) (hx : x ∈ T.nodes) (hx' : x ∉ core) :
    ∃ a, T.outsideRoot core a ∧ x ∈ T.outsideBasin core a := by
  classical
  induction x using (measure T.depth).wf.induction with
  | h x ih =>
    by_cases h : ∃ y, T.upOutside core x y
    · obtain ⟨y,hy⟩ := h
      have hd := T.depth_strict x hx _ hy.2.2.2.2
      obtain ⟨a,ha,_,_,hPath⟩ := ih y hd hy.2.1 hy.2.2.2.1
      exact ⟨a,ha,hx,hx',hPath.head hy⟩
    · exact ⟨x,⟨hx,hx',fun y hy => h ⟨y,hy⟩⟩,hx,hx',Relation.ReflTransGen.refl⟩

theorem ResourceForest.outside_root_unique_path {A : Type*} (T : ResourceForest A)
    (core : Finset A) {x a b : A}
    (ha : T.outsideRoot core a) (hb : T.outsideRoot core b)
    (hp : Relation.ReflTransGen (T.upOutside core) x a)
    (hq : Relation.ReflTransGen (T.upOutside core) x b) : a = b := by
  induction hp using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl =>
    rcases hq.cases_head with he | ⟨z,hz,_⟩
    · exact he
    · exact (ha.2.2 z hz).elim
  | @head x y hxy hp ih =>
    rcases hq.cases_head with he | ⟨z,hz,hTail⟩
    · subst b
      exact (hb.2.2 y hxy).elim
    · have h := T.upOutside_deterministic core hxy hz
      subst z
      exact ih hb hTail

/-- No ordinary resource can lie in two retained outside component
checks attached to different outside roots. This is pathwise, not an
independence assertion about geometric labels of their endpoints. -/
theorem ResourceForest.outside_basin_disjoint {A : Type*} (T : ResourceForest A)
    (core : Finset A) {a b : A} (ha : T.outsideRoot core a) (hb : T.outsideRoot core b)
    (hne : a ≠ b) :
    Disjoint (T.outsideBasin core a) (T.outsideBasin core b) := by
  apply Set.disjoint_left.mpr
  intro x hax hbx
  exact hne (T.outside_root_unique_path core ha hb hax.2.2 hbx.2.2)

end JSP960.BookJointSurvival

