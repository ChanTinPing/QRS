module

public import Response.Cube.Regular
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal.Clock

/-- Facts needed to extend the path one step backwards through a
merge. The empty suffix uses time zero. -/
structure Reach {d n m k : ℕ} {K W : Finset (Edge d)}
    (x : K → ℝ) (B : W → RowData d n m) (e : W) (r : Route d n m k) : Prop where
  visit : (B e).slots ∈ r.p.visits (value x e.val)
  before : r.p.time (B e).slots < value x e.val
  siblings : ∀ f : W, f ≠ e → (B f).clearTo (value x f.val) (r.p.time (B e).slots)

variable {d n m k : ℕ} {K W : Finset (Edge d)} {ρ : Ranking K}
    {x : K → ℝ} {t : ℝ} {q : EventSlot d}
    {F : Finset (EventSlot d)} {ω : Outcome d}

theorem root_reach {B : W → RowData d n (m+1)} (hm : 0 < m) (e : W)
    (pos : ∀ f : W, 0 < value x f.val)
    (regular : ∀ f, goodRows d n (m+1) (B f).slots) :
    Reach x B e (Route.start d n m hm) := by
  refine ⟨⟨mem_univ _,(pos e).le⟩,pos e,?_⟩
  intro f _
  change Route.clear (subtree d n) (B f).slots (min (value x f.val) 0)
  rw [min_eq_right (pos f).le]
  exact clear_zero _ _ _ _ (regular f)

theorem step_time (r : Route d n (d-2) k) (hm : d-2 ≤ m+1)
    (j : Fin (m+1)) (i a : Fin 3) (y : (row (subtree d (n+1)) (m+1)).Ω) :
    (r.next hm j i a).p.time y = (y j a).1 := by
  have h := Route.chosen i a
  change (reorder (young d n) i (Route.flipOf i a) (Route.sibOf i a) (y j)).1 = _
  unfold reorder
  split at h
  · rename_i e
    simp only [e,ite_eq_left,h]
  · rename_i e
    simp only [ite_eq_right e]
    exact congrArg (fun z => (y j z).1) h

theorem Descent.propagate
    {B : W → RowData d (n+1) (m+1)} {L : kids q → RowData d n (d-2)}
    (g : Descent B x q L) (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (c : Cursor ρ B t ω F) (mem : q ∈ F)
    (first : ∀ j ∈ F, j ≠ q → value x (lastKid ρ q) < value x (lastKid ρ j))
    (hm : d-2 ≤ m+1) (e : kids q) {r : Route d n (d-2) k}
    (reach : Reach x L e r) :
    let a : kids q := ⟨lastKid ρ q,last_mem ρ q⟩
    Reach x B ⟨q.1,g.owner⟩ (r.next hm g.idx (g.label e) (g.label a)) := by
  intro a
  let o : W := ⟨q.1,g.owner⟩
  let y := (B o).slots
  let R := r.next hm g.idx (g.label e) (g.label a)
  have top : (y g.idx (g.label a)).1 = value x (lastKid ρ q) := (g.clock a).symm
  obtain ⟨maximum,less⟩ := child_time ord.2 (c.sub mem) known
  have event : R.p.time y = value x (lastKid ρ q) := by
    exact (step_time r hm _ _ _ y).trans top
  change Reach x B o R
  refine ⟨?_,by rw [event]; exact less,?_⟩
  · apply Route.earlier
    · rw [top]; exact less.le
    · intro b
      obtain ⟨f,rfl⟩ := g.label.surjective b
      rw [top,← g.clock]
      exact maximum _ f.property
    · rw [top,← g.rows]
      exact ⟨reach.visit.1,reach.visit.2.trans (maximum _ e.property)⟩
    · rw [← g.rows,← g.clock]
      exact reach.before
    · rw [top]
      exact g.other_rows ord known ready c mem first
    · intro b ne
      obtain ⟨f,rfl⟩ := g.label.surjective b
      rw [← g.rows,← g.rows,← g.clock]
      rw [min_comm]
      exact reach.siblings f (fun eq => ne (congrArg g.label eq))
  · intro f ne
    rw [event]
    exact c.sibling ord known ready first f (fun eq => ne (Subtype.ext eq))

end Response.Cube.Ideal.Clock
