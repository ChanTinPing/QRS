module

public import RegularDensityData
public import RegularPlantedSingle
@[expose] public section

/-! Exact fibre counts for constant weights on a prescribed type window. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked SelfClass Residual

variable {W A X : Type} [Fintype W] [DecidableEq W] {n d : ℕ}
    (τ : (n : ℕ) → socket n d → socket n d) (rev : A → A) (port : W → Fin d → A)
    (tilt : ℕ → (W → ℕ) → ℝ)
    (ban : BanRule d W) (good : (n : ℕ) → Sample W n d → Prop)
    (nn : ∀ n h, 0 ≤ tilt n h)

def retained (σ : Config d n) : Finset (Fin n → W) :=
  univ.filter fun y => 0 < density (τ n) rev port (tilt n) (y,σ) ∧ good n (y,σ) ∧
    ∀ i, violations τ ban n (y,σ) i = 0

def rejected (σ : Config d n) : Finset (Fin n → W) :=
  univ.filter fun y => 0 < density (τ n) rev port (tilt n) (y,σ) ∧
    y ∉ retained τ rev port tilt ban good σ

def Flat (n d : ℕ) (f : (W → ℕ) → ℝ) (Z : ℝ) : Prop :=
  ∀ t, f t ≠ 0 → f t = (Fintype.card (Config d n) : ℝ)⁻¹ / Z

theorem window_flat [Fintype X] (b : X ↪ W) (s : Finset (X → ℕ)) (Z : ℝ) :
    Flat n d (windowTilt d n b s Z) Z := by
  intro t h
  exact ite_eq_left (windowTilt_support b s Z t h)

theorem fibre_exact {C R : ℝ} (hc : 0 < C) (hr : 0 < R)
    (h : Flat n d (tilt n) (R*C)) (σ : Config d n) :
    witness (law τ rev port tilt ban good nn) (fun _ ω => ω.2) C n σ =
      (retained τ rev port tilt ban good σ).card / R := by
  let E := law τ rev port tilt ban good nn
  let L := retained τ rev port tilt ban good σ
  have eq : E.fibre (fun _ ω => ω.2) n σ =
      ∑ y ∈ L, ((Fintype.card (Config d n) : ℝ)⁻¹ / (R*C)) := by
    change (∑ ω : Sample W n d, if ω.2 = σ then E.kept n ω else 0) = _
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ite_true]
    unfold L retained
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    unfold Ensemble.kept
    refine ite_congr rfl ?_ (fun _ => rfl)
    · intro mem
      change density (τ n) rev port (tilt n) (y,σ) = _
      have hpos : 0 < density (τ n) rev port (tilt n) (y,σ) := mem.1
      unfold density at hpos ⊢
      split at hpos
      · rename_i ok
        rw [ite_eq_left ok, h _ hpos.ne']
      · exact (lt_irrefl _ hpos).elim
  change C * E.fibre _ n σ * _ = _
  rw [eq, sum_const, nsmul_eq_mul]
  have z : (Fintype.card (Config d n):ℝ) ≠ 0 := by positivity
  unfold L
  field_simp

#print axioms fibre_exact
end Response.Regular.PairingLimit.Planted
