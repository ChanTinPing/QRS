module

public import Response.Regular.ResidualClass
public import Response.Regular.ProfileMean
@[expose] public section

open Finset Real Filter Topology Equiv Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype C] [LinearOrder C] {n : ℕ}

theorem disintegrate (φ : E × Bool ≃ V × Fin (n+1)) (A : Finset (StarTape V C (n+1)))
    (ok : ∀ x ∈ A, viable x)
    (P : Perm (E × Bool) → (V × Fin (n+1) → Option C) → (V → Option C) → Prop) :
    testedMean φ A P =
      (∑ x ∈ A, (((pairs φ x).filter fun σ => P σ (outTape x) (centreTape x)).card:ℝ)) /
        Fintype.card (Perm (E × Bool)) := by
  have t (σ) :
      ((messageFamily φ A σ).filter fun m =>
        P σ m (centreTape (inTape (groupedNet φ σ) m))).card =
      (A.filter fun x => pairedTape φ σ x ∧ P σ (outTape x) (centreTape x)).card := by
    symm
    refine card_bij (fun x _ => outTape x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨m,e,u⟩ := mem_filter.mp hx
      have z := paired_valid φ σ x (ok x m) e
      unfold pairedTape at e
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e.symm ▸ m,_,z⟩,?_⟩
      rw [e]
      exact u
    · intro x hx y hy e
      have u := (mem_filter.mp hx).2.1
      have v := (mem_filter.mp hy).2.1
      unfold pairedTape at u v
      rw [e,v] at u
      exact u.symm
    · intro m hm
      obtain ⟨r,test⟩ := mem_filter.mp hm
      obtain ⟨a,h,v⟩ := (mem_filter.mp r).2
      have z := ((valid_tape _ rfl m h).mp v).2.1
      refine ⟨_,mem_filter.mpr ⟨a,?_,?_⟩,z.symm⟩
      · unfold pairedTape
        rw [← z]
      · rw [← z]
        exact test
  unfold testedMean
  simp only [t,pairs,filter_filter,card_filter,Nat.cast_sum]
  rw [sum_comm]

theorem transfer (φ : E × Bool ≃ V × Fin (n+1)) (A : Finset (StarTape V C (n+1)))
    (ok : ∀ x ∈ A, viable x)
    (P : Perm (E × Bool) → (V × Fin (n+1) → Option C) → (V → Option C) → Prop)
    {s : ℝ} (h : ∀ x ∈ A, (((pairs φ x).filter fun σ =>
      P σ (outTape x) (centreTape x)).card:ℝ) ≤ s * (pairs φ x).card) :
    testedMean φ A P ≤ s * testedMean φ A (fun _ _ _ => True) := by
  rw [disintegrate φ A ok P,disintegrate φ A ok,← mul_div_assoc,mul_sum]
  simp only [filter_true]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

end Response.Regular.Residual
