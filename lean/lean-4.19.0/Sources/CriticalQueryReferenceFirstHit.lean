module

public import CriticalQueryReferenceResidual
public import Mathlib.Data.Finset.Powerset
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset

variable {V E State : Type*} [DecidableEq V]
/-- One exposure reads an edge attached to the already discovered set,
or takes a deterministic no-read action. All external random choices
are held fixed, e.g. as part of the initial state. -/
structure AnchoredExposure (V E State : Type*) [DecidableEq V] where
  discovered : State→Finset V
  vertices : E→Finset V
  query : State→Option E
  update : State→Bool→State
  anchored : ∀ s e,query s=some e→¬Disjoint (vertices e) (discovered s)
  monotone : ∀ s b,discovered s⊆discovered (update s b)

def AnchoredExposure.next (F : AnchoredExposure V E State) (x : E→Bool) (s : State) : State :=
  F.update s ((F.query s).elim false x)

def AnchoredExposure.run (F : AnchoredExposure V E State) (x : E→Bool) : ℕ→State→State
  | 0,s => s
  | n+1,s => F.run x n (F.next x s)

def AnchoredExposure.hits (F : AnchoredExposure V E State) (A : Finset V) (n : ℕ)
    (s : State) (x : E→Bool) : Prop :=
  ¬Disjoint A (F.discovered (F.run x n s))

theorem AnchoredExposure.discovered_mono (F : AnchoredExposure V E State)
    (x : E→Bool) (n : ℕ) (s : State) :
    F.discovered s⊆F.discovered (F.run x n s) := by
  induction n generalizing s with
  | zero => exact Subset.rfl
  | succ n ih =>
    exact (F.monotone s _).trans (ih (F.next x s))

/-- External agreement determines whether the exploration ever reaches
the fixed planted set. Before that first discovery, two states with
identical external bits take the exact same step. The conclusion is
not that the full post-hit history stays unchanged. -/
theorem AnchoredExposure.hits_congr_off_inside (F : AnchoredExposure V E State)
    (A : Finset V) (n : ℕ) (s : State) (x y : E→Bool)
    (hxy : ∀ e,¬F.vertices e⊆A→x e=y e) :
    F.hits A n s x ↔ F.hits A n s y := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases hPre : Disjoint A (F.discovered s)
    · have hNext : F.next x s=F.next y s := by
        unfold AnchoredExposure.next
        cases he : F.query s with
        | none => rfl
        | some e =>
          have hE : ¬F.vertices e⊆A :=
            fun h => F.anchored s e he (hPre.mono_left h)
          simp only [Option.elim]
          rw [hxy e hE]
      unfold AnchoredExposure.hits
      simp only [AnchoredExposure.run,hNext]
      exact ih (F.next y s)
    · have h (z : E→Bool) : F.hits A (n+1) s z := by
        intro H
        exact hPre (H.mono_right (F.discovered_mono z (n+1) s))
      exact ⟨fun _ => h y,fun _ => h x⟩

/-- The untouched induced graph really has not been read at any earlier
step, even if the policy read present/absent bits between already
discovered vertices. This is pathwise, no independent-clock assertion. -/
theorem AnchoredExposure.unseen_edges_not_queried
    (F : AnchoredExposure V E State) (x : E→Bool) (n : ℕ) (s : State) (e : E)
    (hd : Disjoint (F.vertices e) (F.discovered (F.run x (n+1) s))) :
    F.query s≠some e := by
  intro h
  exact F.anchored s e h (hd.mono_right (F.discovered_mono x (n+1) s))

end JSP960.CriticalQuery.Reference
