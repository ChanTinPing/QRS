module

public import RegularOrdinary
public import RegularLength
public import RegularNearPairCost
@[expose] public section

/-! Positive-side criterion for the full inner window. The ordinary
pairing law and the non-low overlap regimes are discharged here. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

open Equiv

def LowBound {n k : ℕ} (p : ℝ) (j : ℕ) (δ ρ : ℝ)
    (E : Ensemble) (project : (N : ℕ) → E.Sample N → Config (n+1) N)
    (F : Ensemble) (C₁ C₂ : ℝ) (err : ℕ → ℝ) : Prop :=
  ∀ᶠ N in admissible (n+1), ∃ (m : ℕ) (φ : Fin m × Bool ≃ socket N (n+1))
    (u : Perm (Fin m × Bool) → Finset (Twin.Msg (Fin N) k n)),
    (∀ σ, Twin.MixedCut (groupedNet φ σ) (u σ) j δ ρ) ∧
    (∀ σ, |witness E project C₁ N (φ.permCongr σ)| ≤
      (u σ).card / exp (N*warningRate k (n+1) p)) ∧
    permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) /
      exp (2*N*warningRate k (n+1) p) ≤ C₂ * (∑ ω, F.kept N ω) + err N

/-- Sufficient inputs for a fixed choice of marked assignment law
and two-assignment law. The first law uses separate allowed and banned
counts before screening. Only the first law requires a tail bound. -/
structure WindowData (I : Type) [Fintype I] (k n : ℕ) (p : ℝ) (j : ℕ) (δ ρ : ℝ) where
  E : Ensemble
  project : (N : ℕ) → E.Sample N → Config (n+1) N
  τ : (N : ℕ) → socket N (n+1) → socket N (n+1)
  pairs : ∀ᶠ N in admissible (n+1), Function.Involutive (τ N) ∧ ∀ i, τ N i ≠ i
  valid : ∀ᶠ N in admissible (n+1), ∀ ω, E.keep N ω →
    ∃ G, realizes G (mate (τ N) (project N ω)) ∧ G.Colorable k
  x : I → ℝ
  b : ℕ → ℝ
  spec : ∀ i l, |(((n+1:ℕ):ℝ)-1)*x i*x l| < 1
  part : ∀ i, 0 ≤ b i ∧ b i ≤ 1 + traceExcess x i
  cycle : ∀ i, 0 < allowed x b (i+2)
  C₁ : ℝ
  C₂ : ℝ
  positive : 0 < C₁
  ratio : C₂ / C₁^2 = exp (-log (pairDet (((n+1:ℕ):ℝ)-1) x)/2)
  single : E.Joint project (tours τ)
    (fun i => cycleRate (((n+1:ℕ):ℝ)-1) (i+2) * allowed x b (i+2))
    (firstBan (((n+1:ℕ):ℝ)-1) x b) (admissible (n+1))
  length : E.LengthBound (admissible (n+1))
  F : Ensemble
  both : F.Moments (bothBan (((n+1:ℕ):ℝ)-1) x b) (admissible (n+1))
  err : ℕ → ℝ
  vanish : Tendsto err (admissible (n+1)) (𝓝 0)
  low : LowBound (k := k) p j δ ρ E project F C₁ C₂ err

theorem colourable_window {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ n p, 3 ≤ n+1 → Twin.RateWindow k (n+1) p →
      ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧
        (∀ {I : Type} [Fintype I], WindowData I k n p j δ ρ → Tendsto (cdf (n+1) k) (admissible (n+1)) (𝓝 1)) := by
  filter_upwards [pairCost_window hd hu ht] with k hk
  intro n p hn win
  obtain ⟨j,ρ,pos,bound⟩ := hk n p win
  refine ⟨j,ρ,pos,?_⟩
  intro I _ D
  have hc : 0 < D.C₂ := by
    have h := D.positive
    rw [(div_eq_iff (by positivity)).mp D.ratio]
    positivity
  obtain ⟨err,he,h⟩ := bound D.E D.project D.F D.C₁ D.C₂ _ hc D.both D.err D.vanish D.low
  exact colourable_of_pairings D.τ (tours D.τ) D.E D.project hn D.pairs
    (ordinary _ (Nat.succ_pos _) D.pairs) D.valid D.x D.b D.spec D.part D.cycle
    (D.E.ban_summable D.project _ D.x D.single D.length (by omega) D.part)
    D.positive D.ratio D.single (D.E.tail_of_length D.length) D.F D.both err he h

#print axioms colourable_window
end Response.Regular.PairingLimit
