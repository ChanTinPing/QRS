module

public import RegularDensityLaw
public import RegularPlantedAtoms
public import RegularResidualBounds
@[expose] public section

/-! The admissible one-replica samples have a summable cyclic tail. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked SelfClass Residual

variable {k u : ℕ} {p : ℝ}

theorem density_swap {n d : ℕ} (τ : socket n (d+1) → socket n (d+1))
    (tilt : (Star k (d+1) → ℕ) → ℝ) (ω : Sample (Star k (d+1)) n (d+1)) :
    density τ Prod.swap portPair tilt ω = density τ Prod.swap wordLabel tilt ω := by
  have eq : aligned τ Prod.swap (colours portPair ω.1) ω.2 ↔
      aligned τ Prod.swap (colours wordLabel ω.1) ω.2 := by
    exact forall_congr' fun i => (Prod.swap_injective.eq_iff).symm
  unfold density
  simp only [eq]

variable (τ : (n : ℕ) → socket n (u+2) → socket n (u+2))
    (tilt : ℕ → (Star k (u+2) → ℕ) → ℝ)
    (good : (n : ℕ) → Sample (Star k (u+2)) n (u+2) → Prop)

def LightSupport : Prop :=
  ∀ᶠ n in admissible (u+2), ∀ x : StarTape (Fin n) (Fin k) (u+2),
    tilt n (histogram x) ≠ 0 → viable x ∧ Light Prod.fst (join x) (wilds x) (size x)

def smallLoss : Prop :=
  Tendsto (fun n => ∑ ω : Sample (Star k (u+2)) n (u+2),
    if good n ω then 0 else density (τ n) Prod.swap portPair (tilt n) ω) (admissible (u+2)) (𝓝 0)

theorem law_length (pairs : ∀ᶠ n in admissible (u+2), Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (h : Normalized τ Prod.swap portPair tilt (starLaw p)) (valid : LightSupport tilt)
    (loss : smallLoss τ tilt good) :
    (law τ Prod.swap portPair tilt (menuRule k (u+2)) good h.nn).LengthBound (admissible (u+2)) := by
  refine Ensemble.length_of_density _ τ (fun _ ω => ω.2) (fun _ ω => ω.1) tilt pairs
    (Eventually.of_forall fun _ => ⟨Equiv.refl _,fun ω => ⟨density_swap _ _ ω,rfl,rfl⟩⟩)
    (Eventually.of_forall h.nn) valid (law_records _ _ _ _ _ _ _) loss (C₀:=2) ?_ ?_
  · exact (h.total.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))).mono fun _ e => e.le
  · exact Eventually.of_forall (law_loss _ _ _ _ _ _ _)

#print axioms law_length
end Response.Regular.PairingLimit.Planted
