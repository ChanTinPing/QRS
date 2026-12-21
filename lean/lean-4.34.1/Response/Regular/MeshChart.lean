module

public import Response.Regular.MeshLinear
public import Response.Regular.PivotSlots
@[expose] public section

open Finset Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}

abbrev Dir (H : A → A → ℝ) := ↥(active H)
abbrev Idx (r : ℕ) (H : A → A → ℝ) := Fin r ⊕ Option (Dir H)

structure Chart (r : ℕ) (f : X → Fin (n+1) → A × A) (H : A → A → ℝ) where
  E : (Idx r H → ℤ) ≃ₗ[ℤ] (X → ℤ)
  law : ∀ t j, E.symm t (.inr j) = balance f (edge H) t j

variable {f : X → Fin (n+1) → A × A} {H : A → A → ℝ}

theorem chart_exists (b : Integral f (edge H)) : ∃ r, Nonempty (Chart r f H) := by
  obtain ⟨r,G,h⟩ := b
  let E := (LinearEquiv.sumPiEquivProdPi ℤ (Fin r) (Option (Dir H)) (fun _ => ℤ)).trans G
  refine ⟨r,⟨E,?_⟩⟩
  intro t i
  obtain ⟨x,rfl⟩ := E.surjective t
  rw [E.symm_apply_apply]
  exact (congrFun (h (fun j => x (.inl j),fun j => x (.inr j))) i).symm

namespace Chart

variable (B : Chart r f H)
include B

theorem dimension : Fintype.card X = r + (active H).card + 1 := by
  have e := B.E.finrank_eq
  simp only [Module.finrank_pi,Idx,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,
    Dir,Fintype.card_coe] at e
  omega

theorem right (p : X → ℝ) (i : Option (Dir H)) :
    lift B.E.symm.toLinearMap p (.inr i) =
      ∑ x, (column f (edge H) i x:ℝ) * p x := by
  rw [formula]
  exact sum_congr rfl fun x _ => by rw [LinearEquiv.coe_coe,B.law,on_atom]

end Chart
end Response.Regular.Mesh
