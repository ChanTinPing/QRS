module

public import RegularPlantedSingle
@[expose] public section

/-! Conversion from the socket sample to the exact type coefficients,
including the change of coordinates for a pair of words. -/
open Finset Filter Real Equiv Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked Pivot

variable {X W A B E : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype E] [DecidableEq E] [DecidableEq A] [Fintype A] {N k d : ℕ}

theorem window_mass (φ : E × Bool ≃ socket N (d+1)) (τ : socket N (d+1) → socket N (d+1))
    (hτ : ∀ a b, τ (φ (a,b)) = φ (a,!b))
    (b : X ↪ W) (s : Finset (X → ℕ)) (Z : ℝ)
    (r : B → B) (port : W → Fin (d+1) → B) (f : X → Fin (d+1) → A × A)
    (emb : A × A ↪ B) (hr : ∀ a, r (emb a) = emb a.swap)
    (hp : ∀ x j, port (b x) j = emb (f x j))
    (ok : ∀ v, Response.ER.Profile.matching Prod.swap (Low.labels φ f v) = proportion Prod.swap (Low.labels φ f v))
    (size : ∀ t ∈ s, ∑ x, t x = N) :
    (∑ ω, density τ r port (windowTilt (d+1) N b s Z) ω) =
      (∑ t ∈ s, coefficient (Fintype.card E) N Prod.swap f t) / Z := by
  have ts := exact_types Prod.swap f φ ok s (by simpa using size)
  rw [Fintype.card_fin] at ts
  rw [← ts,Fintype.sum_prod_type,Finset.sum_div]
  symm
  refine Fintype.sum_of_injective (fun v : Fin N → X => b ∘ v)
    (fun _ _ h => funext fun i => b.injective (congrFun h i)) _ _ ?_ ?_
  · intro y hy
    have e : windowTilt (d+1) N b s Z (histogram y) = 0 := by
      by_contra z
      exact hy (windowTilt_preimage b s Z y z)
    simp [density,e]
  intro v
  rw [← φ.permCongr.sum_comp]
  simp only [density,windowTilt_image]
  by_cases hv : histogram v ∈ s
  · simp only [hv,↓reduceIte]
    rw [Response.ER.Profile.matching,Finset.sum_div,Finset.sum_div]
    refine sum_congr rfl fun σ _ => ?_
    have e := aligned_fit φ τ hτ Prod.swap Prod.swap_swap r emb hr (Low.labels φ f v)
      (colours port (b ∘ v)) (fun _ => hp _ _) σ
    rw [← Fintype.card_congr φ.permCongr]
    unfold fit
    simp only [e,ite_div,zero_div,one_div,Function.comp_apply]
  · simp [hv]

private def regroup (k : ℕ) : Labels (Fin k) × Labels (Fin k) ↪ Port k × Port k :=
  let c (a : Port k × Port k) := ((a.1.1,a.2.1),(a.1.2,a.2.2))
  ⟨c,Function.Involutive.injective (f:=c) (fun _ => rfl)⟩

theorem single_mass (φ : E × Bool ≃ socket N (d+1)) (τ : socket N (d+1) → socket N (d+1))
    (hτ : ∀ a b, τ (φ (a,b)) = φ (a,!b)) (k : ℕ) (p : ℝ) (η : ℕ → ℝ) :
    (∑ ω, density τ Prod.swap portPair (singleTilt k d p η N) ω) =
      (∑ t ∈ Mesh.Chart.window (Slot.singlePort (n:=d) (C:=Fin k)) (fun w => starLaw p w.val) N (η N),
        coefficient (Fintype.card E) N Prod.swap Slot.singlePort t) /
        (exp (N*Low.rate k (d+1) p) * singleConstant k d p) :=
  window_mass φ τ hτ _ _ _ _ _ _ (Function.Embedding.refl _) (fun _ => rfl)
    (fun _ _ => rfl) (single_probability φ) (fun _ h => (Mesh.Chart.mem.mp h).1.1)

theorem pair_mass (φ : E × Bool ≃ socket N (d+1)) (τ : socket N (d+1) → socket N (d+1))
    (hτ : ∀ a b, τ (φ (a,b)) = φ (a,!b)) (k : ℕ) (p : ℝ) (η : ℕ → ℝ) :
    (∑ ω, density τ replicaRev replicaPort (pairTilt k d p η N) ω) =
      Low.central (Fin k) d (Fintype.card E) N p (η N) /
        (exp (N*(2*Low.rate k (d+1) p)) * pairConstant k d p) :=
  window_mass φ τ hτ _ _ _ _ _ _ (regroup k) (fun _ => rfl)
    (fun _ _ => rfl) (double_probability φ) (fun _ h => (Mesh.Chart.mem.mp h).1.1)

#print axioms single_mass
#print axioms pair_mass
end Response.Regular.PairingLimit.Planted
