module

public import Response.ER.Deletion
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Delay
variable {V : Type} [Fintype V] (C : Type)

def feasible (G : Graph V) (j : ℕ) :=
  ∃ σ : V → Option C, (gone σ).card ≤ j ∧ proper G σ

theorem feasible_some (G : Graph V) : ∃ j, feasible C G j := by
  exact ⟨Fintype.card V,fun _ => none,card_le_univ _,by simp [proper]⟩

open scoped Classical in
def energy (G : Graph V) := Nat.find (feasible_some C G)

theorem energy_le {G : Graph V} {j : ℕ} : energy C G ≤ j ↔ feasible C G j := by
  classical
  constructor
  · intro h
    obtain ⟨σ,hc,hσ⟩ := Nat.find_spec (feasible_some C G)
    exact ⟨σ,hc.trans h,hσ⟩
  exact Nat.find_min' (feasible_some C G)

theorem lost_eq (G : Graph V) (j : ℕ) :
    lost C j G = if energy C G ≤ j then 0 else 1 := by
  unfold lost
  split
  · rename_i h; rw [ite_eq_left ((energy_le C).mpr h)]
  · rename_i h; rw [ite_eq_right (mt (energy_le C).mp h)]

variable [DecidableEq V]
theorem one_edge (G : Graph V) (x y : V) :
    energy C G ≤ energy C (edge x y G) ∧ energy C (edge x y G) ≤ energy C G + 1 := by
  constructor
  · obtain ⟨σ,hc,hσ⟩ := (energy_le C (G := edge x y G)).mp le_rfl
    exact (energy_le C).mpr ⟨σ,hc,((proper_edge _ _ _ _).mp hσ).1⟩
  obtain ⟨σ,hc,hσ⟩ := (energy_le C (G := G)).mp le_rfl
  let τ := Function.update σ x none
  have ht : gone τ ⊆ insert x (gone σ) := by
    intro u hu
    by_cases he : u = x
    · simp [he]
    · exact mem_insert_of_mem (by simpa [gone,τ,he] using hu)
  refine (energy_le C).mpr ⟨τ,(card_le_card ht).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right hc _)),(proper_edge _ _ _ _).mpr ⟨?_,fun i => Or.inl (by simp [τ])⟩⟩
  intro e he i
  by_cases h1 : e.1 = x
  · exact Or.inl (by simp [τ,h1])
  by_cases h2 : e.2 = x
  · exact Or.inr (by simp [τ,h2])
  simpa [τ,h1,h2] using hσ e he i
end Response.ER.Delay
