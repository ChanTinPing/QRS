module

public import RegularPruneDefs
public import Response.Regular.ResidualTransfer
@[expose] public section

/-! On the central window each compatible tape has the same density.
Rejecting a decoded-message test therefore gives its normalized tested mean. -/
open Finset Equiv Response.ER.Profile Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked Residual

variable {k d n m : ℕ}
    (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (φ : Fin m × Bool ≃ socket n (d+1))
    (hτ : ∀ a b, τ n (φ (a,b)) = φ (a,!b))

private theorem net_eq {S V : Type} {G H : Net S V}
    (src : G.src = H.src) (rev : G.rev = H.rev) : G = H := by
  cases G
  cases H
  cases src
  cases rev
  rfl

include hτ in
theorem event_grouped
    (P : Twin.Graph (Fin n) d → Twin.Msg (Fin n) k d → (Fin n → Option (Fin k)) → Prop)
    (x : StarTape (Fin n) (Fin k) (d+1)) (σ : Perm (Fin m × Bool)) :
    event τ P (x,φ.permCongr σ) ↔ P (groupedNet φ σ) (outTape x) (centreTape x) := by
  have eq := mate_permCongr φ (τ n) hτ σ
  constructor
  · intro test
    exact test (groupedNet φ σ) rfl eq.symm
  · intro test G src rev
    have same : G = groupedNet φ σ := net_eq src (rev.trans eq)
    subst G
    exact test

include hτ in
theorem tested_identity (p : ℝ) (ε : ℕ → ℝ) (hc : 0 < singleConstant k d p)
    (ok : ∀ x ∈ supportSet k d p ε n, viable x)
    (P : Twin.Graph (Fin n) d → Twin.Msg (Fin n) k d → (Fin n → Option (Fin k)) → Prop) :
    (∑ ω, if event τ P ω then 0 else density (τ n) Prod.swap portPair (singleTilt k d p ε n) ω) =
      testedMean φ (supportSet k d p ε n) (fun σ m h => ¬ P (groupedNet φ σ) m h) /
        (Real.exp (n*Low.rate k (d+1) p) * singleConstant k d p) := by
  let Z := Real.exp (n*Low.rate k (d+1) p) * singleConstant k d p
  let w := singleTilt k d p ε n
  let A := supportSet k d p ε n
  let tested (x : StarTape (Fin n) (Fin k) (d+1)) :=
    @Finset.filter _ (fun σ => ¬ P (groupedNet φ σ) (outTape x) (centreTape x))
      (fun _ => Classical.propDecidable _) (pairs φ x)
  have row (x : StarTape (Fin n) (Fin k) (d+1)) :
      (∑ σ : Config (d+1) n,
        if event τ P (x,σ) then 0 else density (τ n) Prod.swap portPair w (x,σ)) =
        ((tested x).card:ℝ) * w (histogram x) := by
    rw [← φ.permCongr.sum_comp]
    calc
      _ = ∑ σ, if pairedTape φ σ x ∧ ¬ P (groupedNet φ σ) (outTape x) (centreTape x)
          then w (histogram x) else 0 := by
        refine sum_congr rfl fun σ _ => ?_
        have eq : aligned (τ n) Prod.swap (colours portPair x) (φ.permCongr σ) ↔
            pairedTape φ σ x := by
          refine ⟨tape_pair τ φ hτ σ x, fun h s => ?_⟩
          have z := (aligned_wordLabel φ (τ n) hτ σ x).mpr h s
          simpa only [colours, wordLabel, Prod.swap_swap] using congrArg Prod.swap z
        rw [event_grouped τ φ hτ]
        unfold density
        rw [eq]
        by_cases h : pairedTape φ σ x <;>
          by_cases h' : P (groupedNet φ σ) (outTape x) (centreTape x) <;> simp [h, h']
      _ = _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply congrArg (fun s : Finset (Perm (Fin m × Bool)) => (s.card:ℝ) * w (histogram x))
        ext s
        simp only [tested, pairs, mem_filter, mem_univ, true_and]
  change (∑ ω, if event τ P ω then 0 else density (τ n) Prod.swap portPair w ω) =
    testedMean φ A (fun σ m h => ¬ P (groupedNet φ σ) m h) / Z
  rw [Fintype.sum_prod_type, disintegrate φ A ok]
  simp_rw [row]
  change (∑ x, ((tested x).card:ℝ) * w (histogram x)) =
    (∑ x ∈ A, ((tested x).card:ℝ)) / Fintype.card (Perm (Fin m × Bool)) / Z
  have restrict :
      (∑ x ∈ A, ((tested x).card:ℝ) * w (histogram x)) =
        ∑ x, ((tested x).card:ℝ) * w (histogram x) := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    have zero : w (histogram x) = 0 := by
      by_contra nonzero
      exact hx (mem_filter.mpr ⟨mem_univ _, nonzero⟩)
    rw [zero, mul_zero]
  rw [← restrict, sum_div, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have flat : Flat n (d+1) w Z := window_flat _ _ _
  rw [flat _ (mem_filter.mp hx).2, ← Fintype.card_congr φ.permCongr]
  have hZ : 0 < Z := mul_pos (Real.exp_pos _) hc
  field_simp [hZ.ne']

end Response.Regular.PairingLimit.Planted
