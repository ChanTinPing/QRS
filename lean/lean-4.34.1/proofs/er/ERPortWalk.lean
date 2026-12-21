module

public import ERLocalPeel
@[expose] public section

/-! A port test needs only the public partition into stars and the
incoming letters. Even a self loop witnesses arbitrarily many steps
because the walk can take its other port again. -/
noncomputable section
namespace Response.ERLower
open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical

variable {V D : Type} [DecidableEq V] [DecidableEq D] {m k : ℕ}

def follows (w : PairWord D m) (g : Slots m → Option (Fin k)) (h : ℕ) :
    ℕ → Slots m → Prop
  | 0, _ => True
  | r+1, u => ∃ v, w v = w u ∧ v ≠ u ∧ v.1.val < m-h ∧
      residualPorts w (missingList w g) v.1 ∧ follows w g h r (opposite v)

def live (w : PairWord D m) (g : Slots m → Option (Fin k)) (h r : ℕ) (i : Fin m) :=
  i.val < m-h ∧ residualPorts w (missingList w g) i ∧ follows w g h r (i,true)

def glued (h : ℕ) (s : MarkedSample m k) :=
  ∀ i : Fin m, i.val < m-h → s.2.1 (i,false) = s.2.2 (i,true) ∧
    s.2.1 (i,true) = s.2.2 (i,false)

def aliveCount (h r : ℕ) (w : PairWord D m) (s : MarkedSample m k) :=
  (univ.filter (live (w ∘ s.1) s.2.1 h r)).card

variable {w : PairWord V m} {p : PairWord D m}
  (he : ∀ u v, w u = w v ↔ p u = p v)
  (g : Slots m → Option (Fin k))

include he in
theorem same_missing (u : Slots m) :
    missingList w g (w u) = missingList p g (p u) := by
  simp only [missingList,he]

include he in
theorem same_residual (i : Fin m) :
    residualPorts w (missingList w g) i ↔ residualPorts p (missingList p g) i := by
  simp only [residualPorts,same_missing he g]

include he in
theorem same_valid [NeZero k] (out : Slots m → Option (Fin k))
    (ok : ValidMessages p g out) : ValidMessages w g out := by
  constructor
  · intro x
    by_cases h : ∃ u, w u = x
    · obtain ⟨u,rfl⟩ := h
      rw [same_missing he g]
      exact ok.1 _
    exact ⟨0,mem_filter.mpr ⟨mem_univ _,fun u e => (h ⟨u,e⟩).elim⟩⟩
  · intro u a
    simpa only [missingExcept,he] using ok.2 u a

include he in
theorem follows_of_walk (h r : ℕ) (u : Slots m)
    (walk : walkFrom (retainedResidual w (missingList w g) (holes m h))
      r (w (opposite u)) (w u)) : follows p g h r u := by
  induction r generalizing u with
  | zero => trivial
  | succ r ih =>
    obtain ⟨z,⟨_,i,hi,hl,hor⟩,hne,hw⟩ := walk
    have old : i.val < m-h := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
    have step (v : Slots m) (iv : v.1 = i) (a : w v = w u) (b : w (opposite v) = z) :
        follows p g h (r+1) u := by
      refine ⟨v,(he _ _).mp a,?_,iv.symm ▸ old,(same_residual he g v.1).mp ?_,ih _ ?_⟩
      · rintro rfl
        exact hne b.symm
      · rwa [iv]
      · rwa [opposite_involutive,a,b]
    rcases hor with ⟨a,b⟩ | ⟨b,a⟩
    · exact step (i,false) rfl a b
    · exact step (i,true) rfl a b

theorem follows_loop (h r : ℕ) (i : Fin m) (hi : i.val < m-h)
    (hr : residualPorts p (missingList p g) i)
    (heq : p (i,false) = p (i,true)) : follows p g h r (i,true) := by
  induction r with
  | zero => trivial
  | succ r ih => exact ⟨(i,false),heq,by simp,hi,hr,ih⟩

theorem charge_le_alive [NeZero k] (h r : ℕ) (w : PairWord V m) (p : PairWord D m)
    (e : ∀ u v, w u = w v ↔ p u = p v) (s : MarkedSample m k)
    (ok : ValidMessages (p ∘ s.1) s.2.1 s.2.2) (gl : glued h s) :
    charge h r w s ≤ aliveCount h r p s := by
  have he' : ∀ u v, (w ∘ s.1) u = (w ∘ s.1) v ↔ (p ∘ s.1) u = (p ∘ s.1) v :=
    fun u v => e _ _
  rw [charge,ite_eq_left (same_valid he' _ _ ok)]
  apply card_le_card
  intro i hi
  obtain ⟨old,test⟩ := mem_filter.mp hi
  have o := (mem_filter.mp old).2
  obtain ⟨res,hw⟩ := test.resolve_left (not_not.mpr (gl i o))
  have hr := (same_residual he' _ i).mp res
  refine mem_filter.mpr ⟨mem_univ _,o,hr,?_⟩
  rcases hw with eq|path
  · exact follows_loop _ h r i o hr ((he' _ _).mp eq)
  · exact follows_of_walk he' _ h r (i,true) path

#print axioms charge_le_alive
end Response.ERLower
