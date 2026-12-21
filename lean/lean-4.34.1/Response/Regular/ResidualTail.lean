module

public import Response.Regular.ResidualMean
@[expose] public section

open Finset Equiv Response.ER.Warning Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {E V C : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C] {n : ℕ}

def isolated (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool))
    (x : StarTape V C (n+1)) :=
  (univ.filter fun v => centreTape x v = none) \ (active φ σ x).image Prod.fst

omit [Fintype E] [DecidableEq E] in
theorem isolated_valid (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool))
    (x : StarTape V C (n+1)) :
    (∀ v ∈ isolated φ σ x, centreTape x v = none) ∧
    ∀ i, (groupedNet φ σ).residual (outTape x) i → (groupedNet φ σ).src i ∉ isolated φ σ x := by
  refine ⟨fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2,fun i hi h => ?_⟩
  exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)

omit [Fintype E] [DecidableEq E] in
theorem isolated_size (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool))
    (x : StarTape V C (n+1)) :
    histogram (centreTape x) none ≤ (isolated φ σ x).card + (active φ σ x).card := by
  rw [histogram,Fintype.card_subtype]
  unfold isolated
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)

theorem isolated_tail (φ : E × Bool ≃ V × Fin (n+1)) (x : StarTape V C (n+1))
    (ok : viable x) (size : 1 < (wilds x).card) {A s : ℝ} (pos : 0 < s)
    (cap : ∀ c, ((hits x c).card:ℝ) ≤ A)
    (small : 2 * Fintype.card C * A^2 / (wilds x).card ≤ s)
    {b : ℕ} (soft : (b:ℝ) + 2*s ≤ histogram (centreTape x) none) :
    (((pairs φ x).filter fun σ => (isolated φ σ x).card < b).card:ℝ) ≤
      (4 / s) * (pairs φ x).card := by
  have h := (mean_bound x size cap).trans small
  refine le_trans ?_ ((self φ x).tail size (shared x) (shared_range x) pos |>.trans ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro σ hσ
    obtain ⟨u,v⟩ := mem_filter.mp hσ
    refine mem_filter.mpr ⟨u,?_⟩
    rw [score_eq ok (mem_filter.mp u).2]
    have z := isolated_size φ σ x
    have l : (histogram (centreTape x) none:ℝ) ≤ (isolated φ σ x).card + (active φ σ x).card := by exact_mod_cast z
    linarith only [h,soft,l,Nat.cast_lt (α:=ℝ) |>.mpr v]
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sq,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ pos).mpr (by linarith)) pos.le

end Response.Regular.Residual
