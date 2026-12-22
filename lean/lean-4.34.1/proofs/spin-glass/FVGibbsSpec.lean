module

public import FVChaos
public import Mathlib.MeasureTheory.Measure.Prokhorov
@[expose] public section

/-!
# Microscopic spin laws and the distance-ordered exterior on the line

We use the product topology on Boolean spin configurations. The physical
spin takes values ±1. State carries the weak topology of probability laws.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

abbrev Config := ℤ → Bool
abbrev State := ProbabilityMeasure Config

def spin (s : Config) (i : ℤ) : ℝ := if s i then 1 else -1
def word (s : Config) (w : List ℤ) : ℝ := (w.map (spin s)).prod
def code (p : State) (w : List ℤ) := ∫ s, word s w ∂(p : Measure Config)

def turn (s : Config) : Config := fun i => !(s i)

theorem continuous_turn : Continuous turn := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)

def reverse (p : State) : State := p.map turn

def extend {L : ℕ} (z : ℤ) (x : SpinChain.Spin L) : Config :=
  fun i => if z ≤ i then if h : (i-z).toNat < L then x ⟨(i-z).toNat,h⟩ else true else true

def mass (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) : SpinChain.Spin (size n) → ℝ :=
  ChainBoundary.law β σ 1 (project (size n) (left j n) σ ω)

theorem mass_nonneg (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (x : SpinChain.Spin (size n)) :
    0 ≤ mass β σ j n ω x := by
  unfold mass ChainBoundary.law Covariance.law Covariance.norm Covariance.ray
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem mass_total (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) :
    ∑ x, mass β σ j n ω x = 1 := by
  unfold mass ChainBoundary.law Covariance.law
  rw [← Finset.sum_div]
  apply div_self
  unfold Covariance.ray
  exact
    (Finset.sum_pos (fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty).ne'

/-- Extending by plus spins preserves the total mass of the finite Gibbs law. -/
theorem plus_mass_normalization (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) :
    (Measure.sum fun x =>
      ENNReal.ofReal (mass β σ j n ω x) • Measure.dirac (extend (left j n) x)) Set.univ = 1 := by
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mass_nonneg β σ j n ω x),
    mass_total, ENNReal.ofReal_one]

/-- Finite-volume Gibbs law extended by the fixed plus exterior. -/
def plus (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) : State :=
  ⟨Measure.sum fun x => ENNReal.ofReal (mass β σ j n ω x) • Measure.dirac (extend (left j n) x),
    ⟨plus_mass_normalization β σ j n ω⟩⟩

def coeff (β σ : ℝ) (ω : Ω) (i j : ℤ) :=
  β * ((i-j).natAbs : ℝ)^(-σ) * ω (min i j,max i j)

def trunc (β σ : ℝ) (ω : Ω) (i : ℤ) (m : ℕ) (s : Config) :=
  ∑ k ∈ Finset.range m,
    (coeff β σ ω i (i-(k+1:ℕ)) * spin s (i-(k+1:ℕ)) +
     coeff β σ ω i (i+(k+1:ℕ)) * spin s (i+(k+1:ℕ)))

def bad (β σ : ℝ) (ω : Ω) (i : ℤ) (r : ℕ) (ε : ℝ) : Set Config :=
  {s | ∃ m : ℕ, r < m ∧ ε < |trunc β σ ω i m s - trunc β σ ω i r s|}

def risk (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) (i : ℤ) (r : ℕ) (ε : ℝ) :=
  (plus β σ j n ω : Measure Config).real (bad β σ ω i r ε)

def TailBound (ν : Measure ℝ) (β σ : ℝ) (j : Selection) : Prop :=
  ∀ (i : ℤ) (ε δ : ℝ), 0 < ε → 0 < δ → ∃ R : ℕ, ∀ r ≥ R, ∀ n, i ∈ block j n →
    (∫ ω, risk β σ j n ω i r ε ∂μ ν) ≤ δ

def IsLimit (β σ : ℝ) (j : Selection) (ω : Ω) (p : State) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun n => plus β σ j (u n) ω) atTop (𝓝 p)

def IsGoodLimit (β σ : ℝ) (j : Selection) (ω : Ω) (p : State) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun n => plus β σ j (u n) ω) atTop (𝓝 p) ∧
    ∀ (i : ℤ) (ε δ : ℝ), 0 < ε → 0 < δ → ∀ R : ℕ, ∃ r ≥ R,
      ∀ᶠ n in atTop, risk β σ j (u n) ω i r ε ≤ δ

end
end FVGibbs
