module

public import Response.Regular.TwinCut
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Warning Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {V E C : Type} {n : ℕ} (φ : E × Bool ≃ V × Fin n) (σ : Perm (E × Bool))

def sites (i : E × Bool) := (φ i).1

theorem regular [Fintype E] [Fintype V] [DecidableEq V] (v : V) :
    histogram (sites φ) v = n := by
  rw [hist_sum]
  unfold sites
  rw [Equiv.sum_comp φ (fun i => if i.1 = v then (1:ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

theorem turns (w) : (groupedNet φ σ).rev w ≠ w := by
  obtain ⟨i,rfl⟩ := φ.surjective w
  obtain ⟨⟨a,b⟩,rfl⟩ := σ.surjective i
  rw [grouped_turn]
  cases b <;> simp

theorem transfers {a : V → C}
    (h : ∀ i, a ((groupedNet φ σ).src i) ≠ a ((groupedNet φ σ).dst i)) (i) :
    a ((slotNet (sites φ ∘ σ)).src i) ≠ a ((slotNet (sites φ ∘ σ)).dst i) := by
  rcases i with ⟨i,b⟩
  have t := h (φ (σ (i,b)))
  rw [Net.dst,grouped_turn] at t
  exact t

end Response.Regular.Twin
