module

public import Response.Regular.RepairFresh
public import Response.Regular.RepairProject
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair.Move

variable {W V : Type} [DecidableEq W] [Fintype V] {src : W → V}
    {R : W → W → Prop} {U : Finset W} {q : W → W} {i j : W} (m : Move src R U q i j)

include m

theorem decreases (sym : ∀ a b, R a b → R b a) :
    (cyclic src R U (switched q i j)).card < (cyclic src R U q).card := by
  refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem m.old)
  intro u hu
  obtain ⟨a,b,c,d⟩ := m.unaffected sym hu
  have act := cycle_active _ _ _ _ hu
  obtain ⟨t,z⟩ := mem_filter.mp hu
  refine mem_erase.mpr ⟨a,mem_filter.mpr ⟨t,?_⟩⟩
  rw [branch,ite_eq_left act,m.fixed a b c d] at z
  rw [m.fixed a b c d] at act
  rw [branch,ite_eq_left act]
  have sub : rest U u (q u) ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have e := m.projected sub z
  rwa [m.unchanged t act,m.unchanged (m.stays _ t)
    (by rw [m.turn]; exact m.rev _ t act)] at e

theorem connected : src i ∈ region src R U (switched q i j) (src (q i)) := by
  have h := (mem_filter.mp m.old).2
  rw [branch,ite_eq_left m.active] at h
  refine (mem_filter.mp h).2 _ (origin _ _ _ _ _) ?_
  intro a ha act reached
  obtain ⟨b,t⟩ := mem_erase.mp ha
  obtain ⟨e,z⟩ := mem_erase.mp t
  have c : a ≠ j := fun r => m.cold a z (congrArg src r) act
  have d : a ≠ q j := fun r => m.cold' a z (congrArg src r) act
  have p := m.fixed e b c d
  rw [← p] at act ⊢
  exact hop _ _ _ _ z act reached

end Response.Regular.Repair.Move
