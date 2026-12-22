module

public import ZigzagTransCompletion
import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-! Exact count of completions of an arbitrary injective slot
prescription. The common upper bound on all fibres is sharp by the
falling factorial identity. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Slots
variable {X : Type} [DecidableEq X] {V S : Finset X}

def prescribe (hs : S ⊆ V) (σ : Equiv.Perm V) : S ↪ V :=
  ⟨fun x => σ ⟨x.val,hs x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : V => z.val) (σ.injective h))⟩

def assignments (hs : S ⊆ V) (f : S ↪ V) :=
  univ.filter (fun σ => prescribe hs σ = f)

theorem prescribed_card (hs : S ⊆ V) (f : S ↪ V) :
    (assignments hs f).card = (V.card-S.card).factorial := by
  have low (g : S ↪ V) : (assignments hs g).card ≤ (V.card-S.card).factorial := by
    rw [← Fintype.card_coe]
    refine Slots.fixed (fun σ : assignments hs g => σ.val) Subtype.val_injective hs
      (fun σ ρ x hx => ?_)
    have eq := (mem_filter.mp σ.property).2.trans (mem_filter.mp ρ.property).2.symm
    rw [on_set _ (hs hx),on_set _ (hs hx)]
    exact congrArg (fun l : S ↪ V => (l ⟨x,hx⟩).val) eq
  have e : ∑ g : S ↪ V, (assignments hs g).card = V.card.factorial := by
    have h := sum_fiberwise_of_maps_to (s := (univ : Finset (Equiv.Perm V)))
      (t := (univ : Finset (S ↪ V))) (g := prescribe hs)
      (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
    simpa [assignments,Fintype.card_perm] using h
  refine (low f).antisymm ?_
  by_contra! bad
  have a := sum_lt_sum (s := univ) (f := fun g : S ↪ V => (assignments hs g).card)
    (g := fun _ => (V.card-S.card).factorial)
    (fun _ _ => low _) ⟨f,mem_univ _,bad⟩
  rw [e,sum_const,smul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_coe,
    Fintype.card_coe,mul_comm,Nat.factorial_mul_descFactorial (card_le_card hs)] at a
  exact lt_irrefl _ a

theorem prescribed (hs : S ⊆ V) (f : S ↪ V) :
    ∃ τ : Equiv.Perm V, prescribe hs τ = f := by
  obtain ⟨τ,hτ⟩ := card_pos.mp (show 0 < (assignments hs f).card by
    rw [prescribed_card]; exact Nat.factorial_pos _)
  exact ⟨τ,(mem_filter.mp hτ).2⟩

theorem fixed_eq_assignment (hs : S ⊆ V) (τ : Equiv.Perm V) :
    univ.filter (fixedSlots V S τ) = assignments hs (prescribe hs τ) := by
  ext σ
  rw [assignments,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    ext x
    have e := h x.val x.property
    rw [on_set _ (hs x.property),on_set _ (hs x.property)] at e
    exact e
  intro h x hx
  rw [on_set _ (hs hx),on_set _ (hs hx)]
  exact congrArg (fun l : S ↪ V => (l ⟨x,hx⟩).val) h

theorem fixed_count (hs : S ⊆ V) (τ : Equiv.Perm V) :
    (univ.filter (fixedSlots V S τ)).card = (V.card-S.card).factorial := by
  rw [fixed_eq_assignment hs,prescribed_card]
#print axioms fixed_count

end Response.Zigzag.Replica.FibreRepair.Transition
end
