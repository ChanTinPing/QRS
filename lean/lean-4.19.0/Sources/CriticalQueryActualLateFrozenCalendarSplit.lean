module

public import CriticalQueryFrozenCausalMarkLabels
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X : Type*} [Fintype C] [Fintype X]

omit [Fintype X] in
def appendFrozenTape (m : ℕ) : (n : ℕ)→Path X n→Path X m→Path X (m+n)
  | 0,_,w => w
  | n+1,v,w => (v.1,appendFrozenTape m n v.2 w)

omit [Fintype X] in
def splitFrozenTape (m : ℕ) : (n : ℕ)→Path X (m+n)→Path X n×Path X m
  | 0,w => (PUnit.unit,w)
  | n+1,w =>
    let p := splitFrozenTape m n w.2
    ((w.1,p.1),p.2)

omit [Fintype X] in
def frozenTapeAppendEquiv (m n : ℕ) : Path X n×Path X m≃Path X (m+n) where
  toFun p := appendFrozenTape m n p.1 p.2
  invFun w := splitFrozenTape m n w
  left_inv := by
    intro z
    obtain ⟨v,w⟩:=z
    induction n with
    | zero => cases v; rfl
    | succ n ih =>
      have hh := ih v.2
      change splitFrozenTape m n (appendFrozenTape m n v.2 w)=(v.2,w) at hh
      simp only [splitFrozenTape,appendFrozenTape]
      rw [hh]
      cases v
      rfl
  right_inv := by
    intro z
    induction n with
    | zero => rfl
    | succ n ih =>
      have hh := ih z.2
      change appendFrozenTape m n (splitFrozenTape m n z.2).1 (splitFrozenTape m n z.2).2=z.2 at hh
      simp only [splitFrozenTape,appendFrozenTape]
      rw [hh]
      cases z
      rfl

omit [Fintype C] in
theorem fixed_count_append_frozen_atoms (M : List (C×X)→C→FiniteLaw X)
    (n m : ℕ) (h : List (C×X)) (c : Path C n) (a : Path C m)
    (v : Path X n) (w : Path X m) :
    (fixedCountExplicitUpdates M (m+n) h (appendFrozenTape m n c a)).mass (appendFrozenTape m n v w)=
      (fixedCountExplicitUpdates M n h c).mass v*
        (fixedCountExplicitUpdates M m (finalHistory n h (zipCountLabels n c v)) a).mass w := by
  induction n generalizing h with
  | zero => simp [appendFrozenTape,fixedCountExplicitUpdates,finalHistory,nilLaw]
  | succ n ih =>
    change (M h c.1).mass v.1*
      (fixedCountExplicitUpdates M (m+n) ((c.1,v.1)::h) (appendFrozenTape m n c.2 a)).mass
        (appendFrozenTape m n v.2 w) =
      ((M h c.1).mass v.1*(fixedCountExplicitUpdates M n ((c.1,v.1)::h) c.2).mass v.2)*
        (fixedCountExplicitUpdates M m (finalHistory n ((c.1,v.1)::h) (zipCountLabels n c.2 v.2)) a).mass w
    rw [ih]
    ring

omit [Fintype C] in
theorem fixed_count_split_frozen_law [DecidableEq X]
    (M : List (C×X)→C→FiniteLaw X)
    (n m : ℕ) (h : List (C×X)) (c : Path C n) (a : Path C m) :
    mapLaw (fixedCountExplicitUpdates M (m+n) h (appendFrozenTape m n c a)) (splitFrozenTape m n)=
      join (fixedCountExplicitUpdates M n h c) (fun v=>
        fixedCountExplicitUpdates M m (finalHistory n h (zipCountLabels n c v)) a) := by
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw]
  unfold pathMean
  let e : Path X n×Path X m≃Path X (m+n) := frozenTapeAppendEquiv m n
  calc
    _ = ∑ z : Path X n×Path X m,
          (fixedCountExplicitUpdates M (m+n) h (appendFrozenTape m n c a)).mass (e z)*
            f (splitFrozenTape m n (e z)) := by
      exact (Fintype.sum_equiv e _ _ (fun _=>rfl)).symm
    _ = _ := by
      apply sum_congr rfl
      intro z _
      have hz : splitFrozenTape m n (e z)=z := e.symm_apply_apply z
      rw [hz]
      change (fixedCountExplicitUpdates M (m+n) h (appendFrozenTape m n c a)).mass
          (appendFrozenTape m n z.1 z.2)*f z =
        ((fixedCountExplicitUpdates M n h c).mass z.1*
          (fixedCountExplicitUpdates M m (finalHistory n h (zipCountLabels n c z.1)) a).mass z.2)*f z
      rw [fixed_count_append_frozen_atoms]

#print axioms fixed_count_split_frozen_law
end
end JSP960.CriticalQuery.Predictable
