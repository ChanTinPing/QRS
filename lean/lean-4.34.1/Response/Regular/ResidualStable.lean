module

public import Response.Regular.ResidualLight
@[expose] public section

open Finset Equiv Response.ER.Warning Response.ER.Warning.Net Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C] {n : ℕ}

def labels (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool)) (x : StarTape V C (n+1)) :=
  label Prod.fst (join x) (wilds x) (mates φ σ)

omit [DecidableEq V] in
theorem compatible {φ : E × Bool ≃ V × Fin (n+1)} {σ : Perm (E × Bool)}
    {x : StarTape V C (n+1)} (ok : viable x) (pair : pairedTape φ σ x) :
    Stable (labels φ σ x) (groupedNet φ σ) (outTape x) := by
  intro i hi _
  have j := wild_residual ok pair hi
  have t := wild_residual ok pair (reversed hi)
  have f : join x i (mates φ σ i) := by
    have e := shared_eq pair i
    rw [ite_eq_left hi] at e
    unfold shared at e
    split at e
    · assumption
    · norm_num at e
  have b : join x (mates φ σ i) i := by
    obtain ⟨c,m,h⟩ := f
    exact ⟨c,h,m⟩
  exact along Prod.fst (join x) (wilds x) (mates φ σ)
    (groupedNet φ σ).turn j t f b

def smallBlocks {S : Type} (G : Net S V) (m : S → Option C) (s : ℝ) :=
  ∃ L : V → V, Stable L G m ∧ squares L ≤ s

end Response.Regular.Residual
