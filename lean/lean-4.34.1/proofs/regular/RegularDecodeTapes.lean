module

public import RegularDensityFibre
@[expose] public section

/-! Compatibility decodes the two copies uniquely from their outgoing
messages. Every jointly rejected tape has a rejected projection. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked SelfClass Residual

open Equiv
variable {k d m n : ℕ} (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (φ : Fin m × Bool ≃ socket n (d+1))
    (hτ : ∀ a b, τ n (φ (a,b)) = φ (a,!b)) (σ : Perm (Fin m × Bool))
    (tilt : ℕ → (Star k (d+1) → ℕ) → ℝ)
    (tilt₂ : ℕ → (Star k (d+1) × Star k (d+1) → ℕ) → ℝ)
    (good : (n : ℕ) → Sample (Star k (d+1)) n (d+1) → Prop)

include hτ in
theorem tape_pair (x : Fin n → Star k (d+1))
    (h : aligned (τ n) Prod.swap (colours portPair x) (φ.permCongr σ)) :
    pairedTape φ σ x := by
  apply (aligned_wordLabel φ (τ n) hτ σ x).mp
  exact fun i => congrArg Prod.swap (h i)

include hτ in
theorem tape_retained (x : Fin n → Star k (d+1))
    (h : x ∈ retained τ Prod.swap portPair tilt (menuRule k (d+1)) good (φ.permCongr σ)) :
    pairedTape φ σ x ∧ tilt n (histogram x) ≠ 0 := by
  have pos := (mem_filter.mp h).2.1
  unfold density at pos
  split at pos
  · rename_i ok
    exact ⟨tape_pair τ φ hτ σ x ok,pos.ne'⟩
  · exact (lt_irrefl _ pos).elim

include hτ in
theorem tape_double (y : Fin n → Star k (d+1) × Star k (d+1))
    (h : 0 < density (τ n) replicaRev replicaPort (tilt₂ n) (y,φ.permCongr σ)) :
    pairedTape φ σ (Prod.fst ∘ y) ∧ pairedTape φ σ (Prod.snd ∘ y) ∧
      tilt₂ n (histogram y) ≠ 0 := by
  unfold density at h
  split at h
  · rename_i ok
    exact ⟨tape_pair τ φ hτ σ _ (fun i => congrArg Prod.fst (ok i)),
      tape_pair τ φ hτ σ _ (fun i => congrArg Prod.snd (ok i)),h.ne'⟩
  · exact (lt_irrefl _ h).elim

theorem clear_double {W : Type} (ban : BanRule (d+1) W)
    (y : Fin n → W × W) (s : Config (d+1) n)
    (h : ∀ i, violations τ ban n (Prod.fst ∘ y,s) i = 0)
    (g : ∀ i, violations τ ban n (Prod.snd ∘ y,s) i = 0) :
    ∀ i, violations τ (eitherRule ban) n (y,s) i = 0 := by
  intro i
  specialize h i
  specialize g i
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro P hp ⟨fits',a|b⟩
  · exact filter_eq_empty_iff.mp (card_eq_zero.mp h) hp ⟨fits',a⟩
  · exact filter_eq_empty_iff.mp (card_eq_zero.mp g) hp ⟨fits',b⟩

#print axioms tape_double
#print axioms clear_double
end Response.Regular.PairingLimit.Planted
