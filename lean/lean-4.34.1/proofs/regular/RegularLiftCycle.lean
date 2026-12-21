module

public import RegularLongPins
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# Lift an actual graph cycle to its paired sockets

The incoming socket at a vertex is the mate of the preceding outgoing
socket. A simple cycle of length at least three has distinct neighbors
on its two sides, so these two local sockets are distinct.
-/

open Finset SimpleGraph
open scoped Classical SimpleGraph
noncomputable section
namespace Response.Regular.PairingLimit

/-- Every cycle of a subgraph is witnessed by an actual long socket
pattern, with every patterned edge still in the subgraph. -/
theorem lift_cycle {n d : ℕ} {G : SimpleGraph (Fin n)} {f : socket n d → socket n d}
    (hg : realizes G f) {V : Type} (H : SimpleGraph V) (v : V ↪ Fin n)
    (hv : ∀ a b, H.Adj a b → G.Adj (v a) (v b)) (hn : ¬ H.IsAcyclic) :
    ∃ (i : ℕ) (P : Pins (socket n d)), P ∈ longPins n d i ∧
      (∀ e ∈ P, f e.1 = e.2) ∧
      (∀ e ∈ P, ∃ a b, H.Adj a b ∧ v a = e.1.1 ∧ v b = e.2.1) := by
  have hcycle : ∃ ℓ : ℕ, 3 ≤ ℓ ∧ cycleGraph ℓ ⊑ H := by
    by_contra! h
    exact hn (isAcyclic_iff_free_cycleGraph.mpr fun ℓ hl ⟨c⟩ => (h ℓ hl).false c)
  obtain ⟨ℓ, hℓ, ⟨c⟩⟩ := hcycle
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, ℓ = i + 3 := ⟨ℓ-3, by omega⟩
  let w : Fin (i+3) ↪ Fin n := c.toEmbedding.trans v
  have hadj (j : Fin (i+3)) : H.Adj (c j) (c (j+1)) :=
    c.toHom.map_adj (cycleGraph_adj.mpr (Or.inr (by simp)))
  have hsocket (j : Fin (i+3)) : ∃ s : Fin d, (f (w j,s)).1 = w (j+1) :=
    (hg.2.2 _ _).mp (hv _ _ (hadj j))
  choose s hs using hsocket
  let x (j : Fin (i+3)) : socket n d := (w j,s j)
  let y (j : Fin (i+3)) : socket n d := f (x (j-1))
  have hy (j : Fin (i+3)) : (y j).1 = w j := by
    simpa only [sub_add_cancel] using hs (j-1)
  have htwo : (2 : Fin (i+3)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    rw [Fin.val_two, Fin.val_zero] at h
    omega
  have hneighbors (j : Fin (i+3)) : j+1 ≠ j-1 := by
    intro e
    have h := congrArg (· + (1 : Fin (i+3))) e
    rw [sub_add_cancel, add_assoc, (show (1 : Fin (i+3))+1 = 2 from rfl)] at h
    exact htwo (add_left_cancel (h.trans (add_zero j).symm))
  have hslots (j : Fin (i+3)) : s j ≠ (y j).2 := by
    intro e
    have he : x j = y j := Prod.ext (hy j).symm e
    have h : w (j+1) = w (j-1) := by
      calc
        _ = (f (x j)).1 := (hs j).symm
        _ = (f (y j)).1 := congrArg (fun z => (f z).1) he
        _ = _ := congrArg Prod.fst (hg.1 (x (j-1)))
    exact hneighbors j (w.injective h)
  let labels (j : Fin (i+3)) (b : Fin 2) : Fin d := if b = 0 then s j else (y j).2
  have hlabel (j : Fin (i+3)) : Function.Injective (labels j) := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl | simp [labels, hslots j, (hslots j).symm] at h
  let z : Long.Tour n d (i+3) := ⟨w, fun j => ⟨labels j,hlabel j⟩⟩
  have hout (j : Fin (i+3)) : Long.out z j = x j := rfl
  have hinn (j : Fin (i+3)) : Long.inn z j = y j := Prod.ext (hy j).symm rfl
  have hpair (j : Fin (i+3)) : f (Long.out z j) = Long.inn z (j+1) := by
    rw [hout, hinn]
    simp only [y, add_sub_cancel_right]
  refine ⟨i,Long.pins z,mem_longPins.mpr ⟨z,rfl⟩,?_⟩
  constructor
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    unfold Long.edge Long.orient
    split
    · exact hpair j
    · rw [← hpair j]
      exact hg.1 _
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    unfold Long.edge Long.orient
    split
    · exact ⟨c j,c (j+1),hadj j,rfl,rfl⟩
    · exact ⟨c (j+1),c j,(hadj j).symm,rfl,rfl⟩

end Response.Regular.PairingLimit
