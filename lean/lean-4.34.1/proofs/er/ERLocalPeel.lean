module

public import Response.ERLower.MarkedRepair
@[expose] public section

/-! A bounded non-backtracking test certifies near-colourability.
It sees short cycles by going round them again, so no injectivity test
or additional limit for the number of cycles is needed. -/
noncomputable section
namespace Response.ERLower
open Finset Equiv Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {V : Type} [DecidableEq V] {k m h : ℕ}

def walkFrom (A : V → V → Prop) : ℕ → V → V → Prop
  | 0, _, _ => True
  | r+1, x, y => ∃ z, A y z ∧ z ≠ x ∧ walkFrom A r y z

omit [DecidableEq V] in
theorem walk_mono {A D : V → V → Prop} (sub : ∀ x y, A x y → D x y)
    (r : ℕ) {x y : V} (h : walkFrom A r x y) : walkFrom D r x y := by
  induction r generalizing x y with
  | zero => trivial
  | succ r ih =>
    obtain ⟨z,hz,ne,u⟩ := h
    exact ⟨z,sub _ _ hz,ne,ih u⟩

private theorem walk_inside (A : V → V → Prop) [DecidableRel A] (T : Finset V)
    (dense : ∀ y ∈ T, 1 < ((T.erase y).filter (A y)).card)
    (r : ℕ) (x y : V) (hy : y ∈ T) : walkFrom A r x y := by
  induction r generalizing x y with
  | zero => trivial
  | succ r ih =>
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (dense y hy)
    have step (z) (hz : z ∈ (T.erase y).filter (A y)) (hn : z ≠ x) :
        walkFrom A (r+1) x y :=
      ⟨z,(mem_filter.mp hz).2,hn,ih y z (mem_erase.mp (mem_filter.mp hz).1).2⟩
    by_cases h : u = x
    · exact step v hv (h ▸ ne.symm)
    exact step u hu h

def holes (m h : ℕ) := univ.filter (fun i : Fin m => ¬ i.val < m-h)

def flagged (h r : ℕ) (w : PairWord V m) (g out : Slots m → Option (Fin k))
    (i : Fin m) :=
  ¬ (g (i,false) = out (i,true) ∧ g (i,true) = out (i,false)) ∨
    (residualPorts w (missingList w g) i ∧
      (w (i,false) = w (i,true) ∨
        walkFrom (retainedResidual w (missingList w g) (holes m h)) r (w (i,false)) (w (i,true))))

def deleted (h r : ℕ) (w : PairWord V m) (g out : Slots m → Option (Fin k)) :=
  (holes m h) ∪ univ.filter (flagged h r w g out)

theorem deletion_leaf (h r : ℕ) (w : PairWord V m) (g out : Slots m → Option (Fin k))
    (T : Finset V) (hT : T.Nonempty) :
    ∃ x ∈ T, ((T.erase x).filter
      (retainedResidual w (missingList w g) (deleted h r w g out) x)).card ≤ 1 := by
  by_contra! dense
  let L := missingList w g
  let D := deleted h r w g out
  let A := retainedResidual w L D
  have sub (x y) (u : A x y) : retainedResidual w L (holes m h) x y := by
    obtain ⟨ne,i,hi,p,e⟩ := u
    exact ⟨ne,i,fun a => hi (mem_union_left _ a),p,e⟩
  obtain ⟨x,hx⟩ := hT
  obtain ⟨y,hy⟩ := card_pos.mp ((show 0 < 1 by decide).trans (dense x hx))
  obtain ⟨inT,_,i,hi,p,e⟩ := mem_filter.mp hy
  have hxy : w (i,true) ∈ T := by
    rcases e with ⟨_,q⟩ | ⟨_,q⟩
    · exact q.symm ▸ (mem_erase.mp inT).2
    · exact q.symm ▸ hx
  have found := walk_mono sub r (walk_inside A T dense r (w (i,false)) (w (i,true)) hxy)
  exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨p,Or.inr found⟩⟩))

abbrev MarkedSample (m k : ℕ) :=
  Perm (Slots m) × (Slots m → Option (Fin k)) × (Slots m → Option (Fin k))

def observe (h : ℕ) (s : MarkedSample m k) : ObservedPairs m h := observedPairs h s.1

variable [Fintype V] [Nontrivial V] [NeZero k]

/-- Only marked observed pairs are billed. The fallback covers illegal
star records or a failed packing without conditioning the public law. -/
def charge (h r : ℕ) (w : PairWord V m) (s : MarkedSample m k) : ℕ :=
  if ValidMessages (w ∘ s.1) s.2.1 s.2.2 then
    ((univ.filter fun i : Fin m => i.val < m-h).filter
      (flagged h r (w ∘ s.1) s.2.1 s.2.2)).card
  else m

theorem charge_suffices (h r : ℕ) (w : PairWord V m) (s : MarkedSample m k) :
    oldPairPossible k (charge h r w s) w (observe h s) = 1 := by
  let e : PairCompletions (observe h s) := ⟨s.1,rfl⟩
  unfold charge
  split
  next ok =>
    refine marked_old_possible w _ e _ _ ok (deleted h r (w ∘ s.1) s.2.1 s.2.2)
      (card_le_card ?_) ?_ ?_ (fun T _ => deletion_leaf h r _ _ _ T)
    · intro i hi
      obtain ⟨d,l⟩ := mem_inter.mp hi
      rcases mem_union.mp d with hole|bad
      · exact ((mem_filter.mp hole).2 (mem_filter.mp l).2).elim
      exact mem_filter.mpr ⟨l,(mem_filter.mp bad).2⟩
    · intro i hi
      by_contra a
      exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Or.inl a⟩))
    · intro i hi a eq
      exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨a,Or.inl eq⟩⟩))
  next =>
    unfold oldPairPossible
    refine ite_eq_left ⟨fun _ => 0,?_⟩
    rw [observed_conflicts_eq w _ e]
    simpa only [Fintype.card_fin] using card_le_univ
      (Delay.conflicts (read (w ∘ e.val)) (fun _ => (0 : Fin k)) ∩
        univ.filter (fun i : Fin m => i.val < m-h))

#print axioms charge_suffices
end Response.ERLower
