module

public import Response.SATGraph.OrdinaryFixed
public import Response.SATGraph.Portfolio
@[expose] public section
/-!
# Passing from a matched block to ordinary clause addresses

The left bank is split into consecutive labelled triples, the right bank
is the signed variable inventory. Relabelling keeps the entire partial
graph, including the positions of holes. It is an equivalence even when
some matched edges have identical colours.
-/

open scoped Classical Topology
open Finset Filter Response.ER Response.ER.Probe Response.SATModel
noncomputable section
namespace Response.SATGraph

open Equiv
variable {I J : Type} [Fintype I] [Fintype J] {h : ℕ}

def moveGaps (e : I ≃ J) : Gaps I h ≃ Gaps J h :=
  subtypeEquiv (finsetCongr e) fun s => by
    change s.card = h ↔ (s.map e.toEmbedding).card = h
    rw [card_map]

def moveUsed (e : I ≃ J) (D : Gaps I h) : Used D ≃ Used (moveGaps e D) :=
  subtypeEquiv e fun i => by
    change i ∉ D.val ↔ e i ∉ D.val.map e.toEmbedding
    simp

def moveGraph (e : I ≃ J) : OpenGraph I h ≃ OpenGraph J h :=
  sigmaCongr (moveGaps e) fun D => embeddingCongr (moveUsed e D) e

theorem move_edge (e : I ≃ J) (G : OpenGraph I h) (i : Used G.1) :
    (moveGraph e G).2 (moveUsed e G.1 i) = e (G.2 i) := by
  change e (G.2 ((moveUsed e G.1).symm (moveUsed e G.1 i))) = _
  rw [symm_apply_apply]

theorem flat_rename (e : I ≃ J) (q : Probe.Law I) :
    flatCost (push q e) = flatCost q := by
  unfold flatCost
  rw [Fintype.card_congr e, entropy_push_eq q e (fun _ _ _ _ he => e.injective he)]

def layout3 (n u : ℕ) : Slate.Slot n (u*3) ≃ Ports (n*u) :=
  ((prodCongr (Equiv.refl (Fin n)) finProdFinEquiv.symm).trans
    (prodAssoc _ _ _).symm).trans (prodCongr finProdFinEquiv (Equiv.refl _))

@[simp] theorem layout3_apply {n u : ℕ} (i : Fin n) (j : Fin u) (k : Fin 3) :
    layout3 n u (i,finProdFinEquiv (j,k)) = (finProdFinEquiv (i,j),k) := by
  simp [layout3]


end Response.SATGraph
