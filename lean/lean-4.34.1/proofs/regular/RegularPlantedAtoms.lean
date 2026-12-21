module

public import RegularSpectrum
public import RegularRetained
public import RegularMarkedAtoms
@[expose] public section

/-! A common local limit on a fixed set of incident stars for each law
suffices. The colourability witness and marked moment limits follow from
these data. -/
open Filter Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

open Marked

variable {k u : ℕ} {p : ℝ} {o : Fin k} {j : ℕ} {δ ρ : ℝ}

structure StarData {k : ℕ} (o : Fin k) (u : ℕ) (p : ℝ) (j : ℕ) (δ ρ : ℝ) where
  τ : (n : ℕ) → socket n (u+2) → socket n (u+2)
  pairs : ∀ᶠ n in admissible (u+2), Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i
  π : Word k (u+2) → ℝ
  nonneg : ∀ w, 0 ≤ π w
  K : Kernel (u+2) (Word k (u+2))
  b : ℕ → ℝ
  values : CycleValues π K (menuRule k (u+2)) (Channel.spectrum o p u) b
  part : ∀ i, 0 ≤ b i ∧ b i ≤ Matrix.trace ((Slot.step (Fin k) (u+1) p)^(i+1))
  cycle : ∀ i, b (i+2) < Matrix.trace ((Slot.step (Fin k) (u+1) p)^(i+2+1))
  E : Ensemble
  project : (n : ℕ) → E.Sample n → Config (u+2) n
  tape : (n : ℕ) → E.Sample n → Fin n → Word k (u+2)
  supports : ∀ᶠ n in admissible (u+2), ∀ ω, E.keep n ω →
    viable (tape n ω) ∧ agrees (tape n ω) (mate (τ n) (project n ω))
  firstCount : records E τ project (readBan E tape (menuRule k (u+2)))
  single : AtomLaw E.weight (fun n ω => mate (τ n) (project n ω)) tape π K
  length : E.LengthBound (admissible (u+2))
  F : Ensemble
  project₂ : (n : ℕ) → F.Sample n → Config (u+2) n
  tape₂ : (n : ℕ) → F.Sample n → Fin n → Word k (u+2) × Word k (u+2)
  pairCount : records F τ project₂ (readBan F tape₂ (eitherRule (menuRule k (u+2))))
  both : AtomLaw F.weight (fun n ω => mate (τ n) (project₂ n ω)) tape₂
    (replica π) (replicaKernel K)
  err : ℕ → ℝ
  vanish : Tendsto err (admissible (u+2)) (𝓝 0)
  low : LowBound (k := k) p j δ ρ E project F
    (singleConstant k (u+1) p) (pairConstant k (u+1) p) err

private theorem matching {d : ℕ} (τ : (n : ℕ) → socket n d → socket n d)
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (E : Ensemble) (q : (n : ℕ) → E.Sample n → Config d n) :
    ∀ᶠ n in admissible d, ∀ ω, Function.Involutive (mate (τ n) (q n ω)) ∧
      ∀ i, mate (τ n) (q n ω) i ≠ i := by
  filter_upwards [pairs] with n hn ω
  exact ⟨fun i => by simp [mate,hn.1 _], fun i h => hn.2 ((q n ω).symm i)
    (by simpa [mate] using congrArg (q n ω).symm h)⟩

set_option maxHeartbeats 600000 in
def StarData.toPlanted (D : StarData o u p j δ ρ) : PlantedData o u p j δ ρ where
  E := D.E
  project := D.project
  τ := D.τ
  pairs := D.pairs
  valid := retained_colourable D.E D.τ D.project D.tape D.firstCount D.pairs D.supports
  b := D.b
  part := D.part
  cycle := D.cycle
  single := by
    rw [show ((u+1:ℕ):ℝ) = ((u+2:ℕ):ℝ)-1 by push_cast; ring]
    exact joint_of_pins D.E D.τ D.project D.tape (Nat.succ_pos _) D.values D.firstCount
      (pinLaw_of_atoms _ _ _ _ _ D.nonneg D.values.total
      (matching D.τ D.pairs D.E D.project) D.single)
  length := D.length
  F := D.F
  both := by
    rw [show ((u+1:ℕ):ℝ) = ((u+2:ℕ):ℝ)-1 by push_cast; ring]
    exact moments_of_pins D.F D.τ D.project₂ D.tape₂ (Nat.succ_pos _) D.values D.pairCount
      (pinLaw_of_atoms _ _ _ (replica D.π) _ (fun y => mul_nonneg (D.nonneg y.1) (D.nonneg y.2))
      (replica_total D.π D.values.total) (matching D.τ D.pairs D.F D.project₂) D.both)
  err := D.err
  vanish := D.vanish
  low := D.low

theorem colourable_of_star_atoms (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*Real.exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p → FixedInput (Fin k) (u+1) p →
      ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ o : Fin k, StarData o u p j δ ρ → Tendsto (cdf (u+2) k) (admissible (u+2)) (𝓝 1) := by
  filter_upwards [planted_window hd hu ht] with k hk
  intro u p win g
  obtain ⟨j,ρ,pos,h⟩ := hk u p win g
  exact ⟨j,ρ,pos,fun o D => h o D.toPlanted⟩

#print axioms colourable_of_star_atoms
end Response.Regular.PairingLimit
