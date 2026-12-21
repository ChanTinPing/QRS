module

public import RegularMenuRule
public import RegularLongPins
public import Response.Regular.ResidualCycles
@[expose] public section

/-! A fitted tour that passes the menu test contributes one distinct cyclic
socket per vertex to the residual cycle count. -/
open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit

open SelfClass

variable {n d k L : ℕ} [NeZero L]

private theorem wild_of_join
    (x : StarTape (Fin n) (Fin k) (d+1))
    {F : socket n (d+1) → socket n (d+1)} (turn : Function.Involutive F)
    (ok : viable x) (pair : agrees x F) (s : socket n (d+1))
    (active : Residual.join x s (F s)) : s ∈ Residual.wilds x := by
  have quiet (i : socket n (d+1)) (h : Residual.join x i (F i)) : outTape x i = none := by
    obtain ⟨c, hc, hc'⟩ := h
    have miss : ∀ j, x i.1 j ≠ some c := (mem_filter.mp hc).2
    have miss' : ∀ j, x (F i).1 j ≠ some c := (mem_filter.mp hc').2
    cases e : outTape x i with
    | none => rfl
    | some a =>
      have ha := (signal_hard _ (valid_without _ _ (ok i.1)) a).mp e
      have eq : c = a := (ha c).mp fun j => miss (i.2.succAbove j)
      have hpair := pair (F i)
      rw [turn i, e, ← eq] at hpair
      exact (miss' (F i).2 hpair.symm).elim
  obtain ⟨c, hc, hc'⟩ := active
  have revActive : Residual.join x (F s) (F (F s)) := by
    rw [turn s]
    exact ⟨c, hc', hc⟩
  exact mem_filter.mpr ⟨mem_univ _, Prod.ext ((pair s).symm.trans (quiet (F s) revActive))
    (quiet s ⟨c, hc, hc'⟩)⟩

variable (z : Long.Tour n (d+1) L)
    (x : StarTape (Fin n) (Fin k) (d+1))
    {F : socket n (d+1) → socket n (d+1)}

theorem long_out_mem_cyclic_of_involutive
    (turn : Function.Involutive F) (ok : viable x) (pair : agrees x F)
    (hL : 2 < L) (hf : ∀ e ∈ Long.pins z, F e.1 = e.2)
    (hb : menuRule k (d+1) n (Long.pins z) x) (j : Fin L) :
    Long.out z j ∈ cyclic Prod.fst (Residual.join x) (Residual.wilds x) F := by
  have menus : ∀ e ∈ Long.pins z, Residual.join x e.1 e.2 :=
    hb.resolve_left (by rw [Long.pins_card]; omega)
  have step (i : Fin L) : F (Long.out z i) = Long.inn z (i+1) ∧
      Residual.join x (Long.out z i) (Long.inn z (i+1)) := by
    have hit := hf _ (Long.edge_mem z i)
    have joined := menus _ (Long.edge_mem z i)
    unfold Long.edge Long.orient at hit joined
    split at hit
    next h =>
      rw [ite_eq_left h] at joined
      exact ⟨hit, joined⟩
    next h =>
      rw [ite_eq_right h] at joined
      obtain ⟨c, hc, hc'⟩ := joined
      exact ⟨(congrArg F hit).symm.trans (turn _), c, hc', hc⟩
  have active (i : Fin L) : Residual.join x (Long.out z i) (F (Long.out z i)) := by
    rw [(step i).1]
    exact (step i).2
  have wild (i : Fin L) : Long.out z i ∈ Residual.wilds x :=
    wild_of_join x turn ok pair _ (active i)
  unfold cyclic
  refine (@mem_filter _ _ ?_ _ _).mpr ⟨wild j, ?_⟩
  rw [branch, ite_eq_left (active j)]
  let U := rest (Residual.wilds x) (Long.out z j) (F (Long.out z j))
  let p (i : Fin L) := (Long.out z i).1 ∈
    region Prod.fst (Residual.join x) U F (F (Long.out z j)).1
  change p j
  by_contra opposite
  apply opposite
  have start : p (j+1) := by
    have src : (F (Long.out z j)).1 = (Long.out z (j+1)).1 :=
      (congrArg Prod.fst (step j).1).trans rfl
    unfold p
    rw [← src]
    exact origin _ _ _ _ _
  apply Long.propagate (j+1) start _ j
  intro i hi
  have ne : i ≠ j := fun eq => opposite (eq ▸ hi)
  have hu : Long.out z i ∈ U := by
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨(Long.out_inj z).ne ne, wild i⟩⟩
    rw [(step j).1]
    exact Long.distinct z _ _
  have reach := hop Prod.fst (Residual.join x) U F hu (active i) hi
  rwa [(step i).1] at reach

theorem long_cyclic_budget_of_involutive
    (turn : Function.Involutive F) (ok : viable x) (pair : agrees x F)
    (hL : 2 < L) (hf : ∀ e ∈ Long.pins z, F e.1 = e.2)
    (hb : menuRule k (d+1) n (Long.pins z) x) :
    L ≤ (cyclic Prod.fst (Residual.join x) (Residual.wilds x) F).card := by
  have sub : univ.image (Long.out z) ⊆ cyclic Prod.fst (Residual.join x) (Residual.wilds x) F := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact long_out_mem_cyclic_of_involutive z x turn ok pair hL hf hb i
  have card := card_le_card sub
  rwa [card_image_of_injective _ (Long.out_inj z), card_univ, Fintype.card_fin] at card

variable (τ : socket n (d+1) → socket n (d+1)) (σ : Config (d+1) n)

private theorem mate_turn (turn : Function.Involutive τ) : Function.Involutive (mate τ σ) := by
  intro i
  simp [mate, turn _]

theorem long_out_mem_cyclic
    (turn : Function.Involutive τ) (ok : viable x) (pair : agrees x (mate τ σ))
    (hL : 2 < L) (hf : fits τ σ (Long.pins z))
    (hb : menuRule k (d+1) n (Long.pins z) x) (j : Fin L) :
    Long.out z j ∈ cyclic Prod.fst (Residual.join x) (Residual.wilds x) (mate τ σ) :=
  long_out_mem_cyclic_of_involutive z x (mate_turn τ σ turn) ok pair hL hf hb j

theorem long_cyclic_budget
    (turn : Function.Involutive τ) (ok : viable x) (pair : agrees x (mate τ σ))
    (hL : 2 < L) (hf : fits τ σ (Long.pins z))
    (hb : menuRule k (d+1) n (Long.pins z) x) :
    L ≤ (cyclic Prod.fst (Residual.join x) (Residual.wilds x) (mate τ σ)).card :=
  long_cyclic_budget_of_involutive z x (mate_turn τ σ turn) ok pair hL hf hb

end Response.Regular.PairingLimit
