module

public import RegularDensityLengthLaw
@[expose] public section

/-! Reduction to the total masses and overlap comparison for histogram
windows, including the cost of any extra restriction of the first window. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked SelfClass Residual

structure DensityData (k u : ℕ) (p : ℝ) (j : ℕ) (δ ρ : ℝ) where
  τ : (n : ℕ) → socket n (u+2) → socket n (u+2)
  pairs : ∀ᶠ n in admissible (u+2), Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i
  tilt : ℕ → (Star k (u+2) → ℕ) → ℝ
  tilt₂ : ℕ → (Star k (u+2) × Star k (u+2) → ℕ) → ℝ
  good : (n : ℕ) → Sample (Star k (u+2)) n (u+2) → Prop
  first : Normalized τ Prod.swap portPair tilt (starLaw p)
  second : Normalized τ replicaRev replicaPort tilt₂ (replica (starLaw p))
  light : LightSupport tilt
  loss : smallLoss τ tilt good
  err : ℕ → ℝ
  vanish : Tendsto err (admissible (u+2)) (𝓝 0)
  low : LowBound (k := k) p j δ ρ
    (law τ Prod.swap portPair tilt (menuRule k (u+2)) good first.nn) (fun _ ω => ω.2)
    (law τ replicaRev replicaPort tilt₂ (eitherRule (menuRule k (u+2))) (fun _ _ => True) second.nn)
    (singleConstant k (u+1) p) (pairConstant k (u+1) p) err

variable {k u : ℕ} {p : ℝ} {j : ℕ} {δ ρ : ℝ}

set_option maxHeartbeats 800000 in
def DensityData.toStar (D : DensityData k u p j δ ρ) (o : Fin k)
    (g : FixedInput (Fin k) (u+1) p) (hk : 3 ≤ k) (hu : 2*k ≤ u) : StarData o u p j δ ρ where
  τ := D.τ
  pairs := D.pairs
  π := starLaw p
  nonneg := star_nonneg g
  K := starKernel p k (u+1)
  b := residualValue k u p
  values := cycle_values g o
  part i := (residual_bounds g hk hu i).1
  cycle i := (residual_bounds g hk hu (i+2)).2 (by omega)
  E := law D.τ Prod.swap portPair D.tilt (menuRule k (u+2)) D.good D.first.nn
  project _ ω := ω.2
  tape _ ω := ω.1
  supports := by
    filter_upwards [D.light] with n hn ω h
    apply density_valid (D.τ n) (D.tilt n) (fun x hx => (hn x hx).1) ω
    exact lt_of_lt_of_eq h.1 (density_swap (D.τ n) (D.tilt n) ω)
  firstCount := law_records _ _ _ _ _ _ _
  single := atomLaw D.τ Prod.swap portPair D.tilt (starLaw p)
    (fun a => headTable p (u+1) a.1 a.2) D.pairs (star_nonneg g) (star_hport p g)
      D.first.nn D.first.support D.first.central D.first.total
  length := law_length D.τ D.tilt D.good D.pairs D.first D.light D.loss
  F := law D.τ replicaRev replicaPort D.tilt₂ (eitherRule (menuRule k (u+2)))
    (fun _ _ => True) D.second.nn
  project₂ _ ω := ω.2
  tape₂ _ ω := ω.1
  pairCount := law_records _ _ _ _ _ _ _
  both := by
    rw [← replica_kernel_eq]
    exact atomLaw D.τ replicaRev replicaPort D.tilt₂ (replica (starLaw p))
      (replicaHead p (u+1)) D.pairs (fun w => mul_nonneg (star_nonneg g w.1) (star_nonneg g w.2))
      (replica_hport p g) D.second.nn D.second.support D.second.central D.second.total
  err := D.err
  vanish := D.vanish
  low := D.low

theorem colourable_of_density (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*Real.exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p → FixedInput (Fin k) (u+1) p →
      ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧
        (DensityData k u p j δ ρ → Tendsto (cdf (u+2) k) (admissible (u+2)) (𝓝 1)) := by
  have top : Tendsto (fun i : ℕ => i) atTop atTop := tendsto_id
  filter_upwards [colourable_of_star_atoms hd hu ht, eventually_ge_atTop (20:ℕ),
    (log_grows top).eventually (eventually_ge_atTop 10)] with k h hk l
  intro u p win g
  obtain ⟨j,ρ,pos,H⟩ := h u p win g
  have b := win.2.2.2
  unfold deficit at b
  push_cast at b
  have z : 20 ≤ (k:ℝ) := by exact_mod_cast hk
  have s : 2*(k:ℝ) ≤ u := by nlinarith only [b,z,l,mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ (k:ℝ))]
  exact ⟨j,ρ,pos,fun D => H ⟨0,by omega⟩ (D.toStar _ g (by omega) (by exact_mod_cast s))⟩

#print axioms colourable_of_density
end Response.Regular.PairingLimit.Planted
