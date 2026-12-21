module

public import SATEnergyWordCover
public import Response.SATGraph.PortChange
@[expose] public section

/-!
# Read visible word equality from the actual pairing

The link between left and right warnings is not an added repair
assumption. It follows from the type of each surviving physical edge in
the original pairing, then passes through the actual port renaming and
any open-graph completion. These are the same edges used in the entropy
bound, rather than a second re-sampled graph.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.SATGraph

variable {I A : Type} [Fintype I] {h : ℕ}

theorem exhibited_colour_match (l r : I → A)
    (Q : Pairing Bipartite.flip (Bipartite.col l r))
    (P : OpenGraph I h) (hshow : exhibit P = Bipartite.visible l r Q)
    (x : Used P.1) :
    l x.val = r (P.2 x) := by
  have hEdge : (Sum.inl x.val,Sum.inr (P.2 x)) ∈ exhibit P := ⟨x,rfl⟩
  rw [hshow] at hEdge
  have htype := congrArg Prod.snd (Q.typed hEdge.1)
  exact htype.symm

theorem moved_completion_colour {J : Type} [Fintype J] (rename : I ≃ J)
    (l r : I → A) (Q : Pairing Bipartite.flip (Bipartite.col l r))
    (P : OpenGraph I h) (hshow : exhibit P = Bipartite.visible l r Q)
    (e : Completions (moveGraph rename P)) (x : Used (moveGraph rename P).1) :
    l (rename.symm x.val) = r (rename.symm (e.val x.val)) := by
  obtain ⟨u,rfl⟩ := (moveUsed rename P.1).surjective x
  let x' : Used (moveGraph rename P).1 := moveUsed rename P.1 u
  have he : e.val (rename u.val) = rename (P.2 u) :=
    (restrict_eq (moveGraph rename P) e x').trans (move_edge rename P u)
  change l (rename.symm (rename u.val)) = r (rename.symm (e.val (rename u.val)))
  rw [he]
  simpa only [Equiv.symm_apply_apply] using exhibited_colour_match l r Q P hshow u

variable {n m : ℕ}

theorem matchedWords_from_pairing
    (rename : I ≃ Ports m) (v : Inventory n m)
    (l r : I → A) (Q : Pairing Bipartite.flip (Bipartite.col l r))
    (P : OpenGraph I h) (hshow : exhibit P = Bipartite.visible l r Q)
    (e : Completions (moveGraph rename P)) (hit warn : A → Bool)
    (hRightLegal : ∀ (p q : Ports m), (v p).1 = (v q).1 →
      (v p).2 ≠ (v q).2 → hit (r (rename.symm p)) = true → hit (r (rename.symm q)) = true → False)
    (hRightSends : ∀ (p q : Ports m), (v p).1 = (v q).1 → (v q).2 = !(v p).2 →
      hit (r (rename.symm q)) = true → warn (r (rename.symm p)) = true)
    (hLeftSends : ∀ (i : Fin m) (j : Fin 3),
      (∀ k, k ≠ j → warn (l (rename.symm (i,k))) = true) → hit (l (rename.symm (i,j))) = true) :
    WordHardChecks v (moveGraph rename P) e (fun i j => hit (l (rename.symm (i,j))))
      (fun i j => warn (l (rename.symm (i,j)))) (fun p => hit (r (rename.symm p)))
      (fun p => warn (r (rename.symm p))) := by
  refine ⟨?_,?_,hRightLegal,hRightSends,hLeftSends⟩
  · intro i j hx
    exact congrArg hit (moved_completion_colour rename l r Q P hshow e ⟨(i,j),hx⟩)
  · intro i j hx
    exact congrArg warn (moved_completion_colour rename l r Q P hshow e ⟨(i,j),hx⟩)

#print axioms exhibited_colour_match
#print axioms moved_completion_colour
#print axioms matchedWords_from_pairing
end Response.SATModel.EnergyBridge
