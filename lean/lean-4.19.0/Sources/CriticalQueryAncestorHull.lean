module

public import CriticalQueryReducedAncestryRoles
@[expose] public section

/-! The minimal ancestor hull used by physical ordered fixed-count
stencils. Descending birth ranks ensure a finite chain includes all
parents. Its leaves are marked, so compressing unmarked paths does
not proliferate reduced roles. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def ancestryChain (parent : I→Option I) : ℕ→I→Finset I
  | 0,x => {x}
  | n+1,x => insert x ((parent x).elim ∅ (ancestryChain parent n))

omit [Fintype I] in
theorem ancestry_self (parent : I→Option I) (n : ℕ) (x : I) :
    x∈ancestryChain parent n x := by
  cases n <;> simp [ancestryChain]

omit [Fintype I] in
theorem ancestry_chain_backward_child (parent : I→Option I) (n : ℕ) (x z : I)
    (hz : z∈ancestryChain parent n x) (hne : z≠x) :
    ∃ y∈ancestryChain parent n x,parent y=some z := by
  induction n generalizing x with
  | zero => exact False.elim (hne (mem_singleton.mp hz))
  | succ n ih =>
    rw [ancestryChain,mem_insert,or_iff_right hne] at hz
    cases hP : parent x with
    | none => simp [hP] at hz
    | some a =>
      simp only [hP,Option.elim_some] at hz
      have ha : ancestryChain parent n a⊆ancestryChain parent (n+1) x := by simp [ancestryChain,hP]
      by_cases he : z=a
      · exact ⟨x,ancestry_self _ _ _,by rw [he,hP]⟩
      · obtain ⟨b,hb,hB⟩:=ih a hz he
        exact ⟨b,ha hb,hB⟩

omit [Fintype I] in
theorem ancestry_chain_closed (parent : I→Option I) (rank : I→ℕ)
    (hr : ∀ a b,parent a=some b→ rank b<rank a)
    (n : ℕ) (x z y : I) (hn : rank x≤n)
    (hZ : z∈ancestryChain parent n x) (hY : parent z=some y) :
    y∈ancestryChain parent n x := by
  induction n generalizing x with
  | zero =>
    have hZX := mem_singleton.mp hZ
    rw [hZX] at hY
    have hYN := hr x y hY
    omega
  | succ n ih =>
    rw [ancestryChain,mem_insert] at hZ ⊢
    cases hP : parent x with
    | none =>
      simp only [hP,Option.elim_none,not_mem_empty,or_false] at hZ
      rw [hZ,hP] at hY
      cases hY
    | some a =>
      simp only [hP,Option.elim_some] at hZ ⊢
      rcases hZ with rfl|hZ
      · have he : a=y := Option.some.inj (hP.symm.trans hY)
        exact Or.inr (he ▸ ancestry_self parent n a)
      · apply Or.inr
        exact ih a (by have h := hr x a hP; omega) hZ

def ancestorHull (parent : I→Option I) (n : ℕ) (S : Finset I) : Finset I :=
  S.biUnion (ancestryChain parent n)

omit [Fintype I] in
theorem marked_in_ancestor_hull (parent : I→Option I) (n : ℕ) (S : Finset I) :
    S⊆ancestorHull parent n S := by
  intro z hz
  exact mem_biUnion.mpr ⟨z,hz,ancestry_self _ _ _⟩

omit [Fintype I] in
theorem ancestor_hull_parent_closed (parent : I→Option I) (rank : I→ℕ)
    (hr : ∀ a b,parent a=some b→ rank b<rank a)
    (n : ℕ) (S : Finset I) (hn : ∀ x∈S,rank x≤n)
    (z y : I) (hz : z∈ancestorHull parent n S) (hY : parent z=some y) :
    y∈ancestorHull parent n S := by
  obtain ⟨x,hx,hZ⟩:=mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨x,hx,ancestry_chain_closed parent rank hr n x z y (hn x hx) hZ hY⟩

omit [Fintype I] in
theorem ancestor_hull_unmarked_has_hull_child (parent : I→Option I) (n : ℕ)
    (S : Finset I) (z : I) (hz : z∈ancestorHull parent n S) (hm : z∉S) :
    ∃ x∈ancestorHull parent n S,parent x=some z := by
  obtain ⟨a,ha,hz⟩:=mem_biUnion.mp hz
  have hne : z≠a := fun e=>hm (e.symm ▸ ha)
  obtain ⟨x,hx,hX⟩:=ancestry_chain_backward_child parent n a z hz hne
  exact ⟨x,mem_biUnion.mpr ⟨a,ha,hx⟩,hX⟩

def hullParent (parent : I→Option I) (H : Finset I)
    (h : ∀ x∈H,∀ y,parent x=some y→y∈H) (x : ↥H) : Option ↥H :=
  match hp : parent x.val with
  | none => none
  | some y => some ⟨y,h x.val x.property y hp⟩

omit [Fintype I] [DecidableEq I] in
theorem hull_parent_some_iff (parent : I→Option I) (H : Finset I)
    (h : ∀ x∈H,∀ y,parent x=some y→y∈H) (x y : ↥H) :
    hullParent parent H h x=some y ↔ parent x.val=some y.val := by
  unfold hullParent
  split
  · rename_i he
    simp [he]
  · rename_i z hz
    simp [Subtype.ext_iff,hz]

#print axioms ancestor_hull_parent_closed
#print axioms ancestor_hull_unmarked_has_hull_child
end
end JSP960.CriticalQuery.Predictable

