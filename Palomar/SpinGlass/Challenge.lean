module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Order and Gibbs limits in long-range spin glasses

The overlap results concern one-dimensional and hierarchical Ising spin
glasses. The single-field tilt estimates apply to arbitrary Borel priors
on the Euclidean unit ball. The infinite-line conclusions concern
deterministic intervals and distance-ordered Gibbs fields.
-/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Topology NNReal ENNReal
noncomputable section

namespace GaussianMeasure

/-- Product law of independent Gaussians with the specified means and common variance. -/
def product {I : Type*} [Fintype I] (m : I → ℝ) (v : ℝ≥0) : Measure (I → ℝ) :=
  Measure.pi (fun i => gaussianReal (m i) v)

end GaussianMeasure

namespace Covariance

variable {S U V : Type*} [Fintype S]

/-- The original weight multiplied by its Boltzmann factor. -/
def ray (p g : S → ℝ) (t : ℝ) (i : S) : ℝ := p i * exp (t * g i)

/-- Finite partition sum. -/
def norm (p g : S → ℝ) (t : ℝ) : ℝ := ∑ i, ray p g t i

/-- One normalized Gibbs weight. -/
def law (p g : S → ℝ) (t : ℝ) (i : S) : ℝ := ray p g t i / norm p g t

def base (p : U → ℝ) (w : V → ℝ) (x : U × V) : ℝ := p x.1 * w x.2

def mean (P f : S → ℝ) : ℝ := ∑ i, P i * f i

end Covariance

namespace FiniteField

variable {U I : Type} [Fintype U] [Fintype I]

/-- Independent standard Gaussian coordinates. -/
def std (I : Type) [Fintype I] : Measure (I → ℝ) :=
  GaussianMeasure.product 0 1

def tilt (p : U → ℝ) (A : U → I → ℝ) (v : ℝ) (x : I → ℝ) : U → ℝ :=
  Covariance.law p (fun u => ∑ i, x i * A u i) v

/-- Expectation of a pair drawn independently from the same Gibbs law. -/
def pair (w : U → ℝ) (f : U × U → ℝ) : ℝ :=
  Covariance.mean (Covariance.base w w) f

end FiniteField

namespace GaussianFloor

open FiniteField
variable {I U : Type} [Fintype I] [Fintype U]

abbrev Field (I : Type) := I → ℝ

/-- Multiply each coupling by the prescribed bond amplitude. -/
def diag (c : I → ℝ) : Field I →L[ℝ] Field I :=
  ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj i

/-- Average the conditional two-replica expectation over the common disorder. -/
def annealed (p : U → ℝ) (A : U → I → ℝ) (c : I → ℝ) (f : U × U → ℝ) : ℝ :=
  ∫ x, pair (tilt p A 1 (diag c x)) f ∂std I

end GaussianFloor

namespace ChainOrder

def meanOn (f : ℕ → ℝ) (s n : ℕ) : ℝ :=
  (∑ t ∈ Finset.Ico s (s + n), f t) / (n : ℝ)

end ChainOrder

namespace SpinChain

open GaussianFloor ChainOrder

/-- An Ising configuration on `L` labelled sites, with `true` representing +1. -/
abbrev Spin (L : ℕ) := Fin L → Bool

abbrev Edge (L : ℕ) := Fin L × Fin L

variable {L : ℕ}

def sign (x : Spin L) (i : ℕ) : ℝ :=
  if h : i < L then (if x ⟨i, h⟩ then 1 else -1) else 1

def site (z : Spin L × Spin L) (i : ℕ) : ℝ := sign z.1 i * sign z.2 i

def bond (x : Spin L) (e : Edge L) : ℝ := sign x e.1 * sign x e.2

/-- Distance on an increasing pair of sites, measured along the segment
or by the shorter arc of the cycle. -/
def dist (periodic : Bool) (e : Edge L) : ℕ :=
  let k := e.2.val - e.1.val
  if periodic then min k (L - k) else k

/-- The coupling amplitude, including inverse temperature. Only bonds
with increasing endpoints contribute. -/
def amplitude (periodic : Bool) (β σ : ℝ) (e : Edge L) : ℝ :=
  if e.1 < e.2 then β * (dist periodic e : ℝ) ^ (-σ) else 0

/-- The mean product of the two spin signs over all sites. -/
def overlap (z : Spin L × Spin L) : ℝ := meanOn (site z) 0 L

/-- Annealed two-replica expectation at fixed prior weights. -/
def expect (periodic : Bool) (β σ : ℝ) (p : Spin L → ℝ)
    (f : Spin L × Spin L → ℝ) : ℝ :=
  annealed p bond (amplitude periodic β σ) f

end SpinChain

namespace GaussianOrder

open SpinChain Filter
universe u

/-- Values obtained by averaging over any independent prior law and
over the internal Gaussian couplings, for all positive chain lengths.
The prior is measurable, nonnegative and has nonzero total mass almost surely. -/
def values (per : Bool) (σ β : ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  {v | ∃ (L : ℕ) (_ : 0 < L) (Ω : Type u) (_ : MeasurableSpace Ω)
      (κ : Measure Ω) (_ : IsProbabilityMeasure κ) (p : Ω → Spin L → ℝ),
      (∀ x, Measurable (fun ω => p ω x)) ∧
      (∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) ∧
      v = ∫ ω, expect per β σ (p ω) (fun z => φ (overlap z)) ∂κ}

/-- For both distances, the infima of the expected absolute and squared
overlaps tend to one as inverse temperature tends to infinity. For
unit weights and sufficiently small absolute inverse temperature,
the expected squared overlap is at most `2 / L`. -/
theorem theorem_one {σ : ℝ} (hs : 1/2 < σ) (hu : σ < 1) :
    (∀ per : Bool,
      Tendsto (fun β => sInf (values.{u} per σ β (fun q => |q|))) atTop (𝓝 1) ∧
      Tendsto (fun β => sInf (values.{u} per σ β (fun q => q ^ 2))) atTop (𝓝 1)) ∧
    (∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, |β| ≤ b → ∀ L : ℕ, 0 < L → ∀ per : Bool,
      expect per β σ (fun _ : Spin L => 1) (fun z => overlap z ^ 2) ≤ 2 / (L : ℝ)) := by
  sorry

end GaussianOrder


/-! ## Overlap under a single Gaussian linear tilt -/

namespace Scales

/-- Equation (11), the uniform upper bound on expected negative overlap. -/
def D (v : ℝ) : ℝ :=
  if log v < 32 then 1 else min 1 ((8 * log (log v) + 17) / log v)

end Scales

namespace BorelTilt

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]

/-- The closed Euclidean unit ball. -/
def ball (I : Type) [Fintype I] := {x : I → ℝ | ∑ i, (x i) ^ 2 ≤ 1}

def weight (v : ℝ) (x u : I → ℝ) : ℝ := exp (v * ∑ i, x i * u i)

def overlap (u w : I → ℝ) := ∑ i, w i * u i

def partition (μ : Measure Ω) (A : Ω → I → ℝ) (v : ℝ) (x : I → ℝ) :=
  ∫ u, weight v x (A u) ∂μ

/-- Density of the tilted law on the prior probability space. -/
def density (μ : Measure Ω) (A : Ω → I → ℝ) (v : ℝ) (x : I → ℝ) (u : Ω) :=
  weight v x (A u) / partition μ A v x

/-- Conditional expectation of a function of the two-replica overlap.
The measurable map `A` presents the vector law, and may be the inclusion of the ball. -/
def pair (μ : Measure Ω) (A : Ω → I → ℝ) (v : ℝ) (x : I → ℝ) (f : ℝ → ℝ) :=
  ∫ z, density μ A v x z.1 * density μ A v x z.2 * f (overlap (A z.1) (A z.2)) ∂μ.prod μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

/-- The expected log moment of the overlap is at most `12 * a ^ 2 / v`. -/
theorem signed_full (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v a : ℝ} (hv : 0 < v) (ha : 0 ≤ a) :
    Measurable (fun x => log (pair μ A v x (fun t => exp (-a * t)))) ∧
    Integrable (fun x => log (pair μ A v x (fun t => exp (-a * t)))) (FiniteField.std I) ∧
    (∫ x, log (pair μ A v x (fun t => exp (-a * t))) ∂FiniteField.std I) ≤ 12 * a ^ 2 / v := by
  sorry

/-- The expected negative part of the overlap is at most `D v`. -/
theorem positive_full (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v : ℝ} (hv : 0 < v) :
    Measurable (fun x => pair μ A v x (fun t => max (-t) 0)) ∧
    Integrable (fun x => pair μ A v x (fun t => max (-t) 0)) (FiniteField.std I) ∧
    (∫ x, pair μ A v x (fun t => max (-t) 0) ∂FiniteField.std I) ≤ Scales.D v := by
  sorry

end BorelTilt

namespace PowerTilt

open BorelTilt FiniteField

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

/-- Indicator of overlap at or below the negative threshold `-a`. -/
def event (a t : ℝ) : ℝ := if t ≤ -a then 1 else 0

/-- For `v ≥ 1` and `0 < a ≤ 1`, the annealed probability of overlap
at or below `-a` is at most `20 * v ^ (-(a ^ 2 / 1920))`. -/
theorem power_full (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v a : ℝ} (hv : 1 ≤ v) (ha : 0 < a) (ha' : a ≤ 1) :
    Measurable (fun x => pair μ A v x (event a)) ∧
    Integrable (fun x => pair μ A v x (event a)) (std I) ∧
    (∫ x, pair μ A v x (event a) ∂std I) ≤ 20 * v ^ (-(a ^ 2 / 1920)) := by
  sorry

end PowerTilt

/-! ## Hierarchical Edwards–Anderson model -/

namespace HEA

open Filter FiniteField SpinChain ChainOrder

def size (n : ℕ) := 2 ^ n

/-- Each pair and each level uses an independent Gaussian coordinate. -/
abbrev Noise (n : ℕ) := Edge (size n) × Fin n

abbrev Replicas (n : ℕ) := Spin (size n) × Spin (size n)

variable {n : ℕ}

def step (β σ : ℝ) (k : ℕ) : ℝ := β * (size k : ℝ) ^ (-σ)

/-- A pair receives a bond at a level exactly when its endpoints share a block. -/
def layer (β σ : ℝ) (e : Edge (size n)) (k : Fin n) :=
  if e.1 < e.2 ∧ e.1.val / size (k.val + 1) = e.2.val / size (k.val + 1)
  then step β σ (k.val + 1) else 0

def exponent (β σ : ℝ) (g : Noise n → ℝ) (x : Spin (size n)) : ℝ :=
  ∑ k : Fin n, ∑ e : Edge (size n), layer β σ e k * g (e, k) * bond x e

/-- Expected two-replica observable for the unperturbed hierarchical model. -/
def expect (β σ : ℝ) (n : ℕ) (f : Spin (size n) × Spin (size n) → ℝ) : ℝ :=
  ∫ g, pair (Covariance.law (fun _ => 1) (exponent β σ g) 1) f ∂std (Noise n)

def binary (x y : ℝ) := if x * y < 0 then min |x| |y| else 0

def blockMean (f : ℕ → ℝ) (k i : ℕ) := meanOn f (i * size k) (size k)

/-- Binary loss averaged over the blocks at level `k + 1`. -/
def barLoss (n k : ℕ) (w : Replicas n) : ℝ :=
  (∑ i ∈ Finset.range (size (n - (k + 1))),
    binary (blockMean (site w) k (2 * i)) (blockMean (site w) k (2 * i + 1))) /
    size (n - (k + 1))

/-- Uniformly in depth, the summed binary loss tends to zero and the
expected squared overlap tends to one as inverse temperature grows. -/
theorem limits {σ : ℝ} (hσ : 1/2 < σ) (hu : σ < 1) :
    Tendsto (fun β => ⨆ n : ℕ, ∑ k ∈ Finset.range n, expect β σ n (barLoss n k))
      atTop (𝓝 0) ∧
    Tendsto (fun β => ⨅ n : ℕ, expect β σ n (fun z => overlap z ^ 2))
      atTop (𝓝 1) := by
  sorry

end HEA

namespace QuantitativeHEA

open SpinChain

/-- Explicit high-temperature squared-overlap bound for every depth. -/
theorem high_temperature {β σ : ℝ}
    (hs : 1/2 < σ) (hb : |β| ≤ √((1 - (2 : ℝ) ^ (1 - 2 * σ)) / 32))
    (n : ℕ) :
    HEA.expect β σ n (fun z => overlap z ^ 2) ≤ 2 / (2 : ℝ) ^ n := by
  sorry

end QuantitativeHEA


/-! ## Exterior conditions and finite-variance disorder -/

namespace SpinChain

/-- Each bond contributes once to the energy. -/
def energy {L : ℕ} (periodic : Bool) (σ : ℝ) (g : Edge L → ℝ) (x : Spin L) : ℝ :=
  ∑ e : Edge L with e.1 < e.2,
    (dist periodic e : ℝ) ^ (-σ) * g e * sign x e.1 * sign x e.2

end SpinChain

namespace FVOrder

open FiniteField SpinChain
universe u

/-- Expected squared overlap with independent internal bonds of law `ν`. -/
def square {L : ℕ} (ν : Measure ℝ) (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) :=
  ∫ g, pair (Covariance.law p (energy per σ g) β)
    (fun w => overlap w ^ 2) ∂Measure.pi (fun _ : Edge L => ν)

/-- Expected squared overlaps over independent prior laws at fixed length. -/
def values (ν : Measure ℝ) (per : Bool) (σ β : ℝ) (L : ℕ) : Set ℝ :=
  {v | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (κ : Measure Ω) (_ : IsProbabilityMeasure κ)
      (p : Ω → Spin L → ℝ), (∀ x, Measurable (fun ω => p ω x)) ∧
      (∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) ∧
      v = ∫ ω, square ν per β σ (p ω) ∂κ}

end FVOrder

namespace ChainBoundary

open SpinChain

/-- Internal couplings and one exterior field per site. -/
abbrev Draw (L : ℕ) := (Edge L → ℝ) × (Fin L → ℝ)

variable {L : ℕ}

def vec (x : Spin L) (i : Fin L) : ℝ := sign x i

def charge (c h : Fin L → ℝ) (x : Spin L) : ℝ :=
  ∑ i, c i * h i * vec x i

/-- Finite-volume Gibbs law with the specified exterior fields. -/
def law (β σ : ℝ) (c : Fin L → ℝ) (d : Draw L) : Spin L → ℝ :=
  Covariance.law (fun x => exp (β * charge c d.2 x)) (energy false σ d.1) β

def mag (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) (d : Draw L) : ℝ :=
  Covariance.mean (law β σ c d) (fun x => vec x i)

end ChainBoundary

namespace BoundaryGap

def size (n : ℕ) : ℕ := 4 ^ (n + 1)

/-- The local index of the origin in each interval. -/
abbrev Selection := ∀ n, Fin (size n)

def left (j : Selection) (n : ℕ) : ℤ := -((j n).val : ℤ)

def block (j : Selection) (n : ℕ) : Set ℤ :=
  Set.Ico (left j n) (left j n + size n)

/-- The origin is in the middle half of each interval. -/
def Middle (j : Selection) : Prop :=
  ∀ n, size n ≤ 4 * (j n).val ∧ 4 * (j n).val < 3 * size n

end BoundaryGap

namespace InfiniteExterior

/-- One disorder array for all intervals and exterior signs. A physical
bond uses the increasing key. -/
abbrev Ω := ℤ × ℤ → ℝ

/-- Exterior field through an equal number of terms on the left and right rays. -/
def naturalCut {L : ℕ} (z : ℤ) (σ : ℝ) (i : Fin L) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    (((i.val + 1 + k : ℕ) : ℝ) ^ (-σ) * ω (z - 1 - k, z + i.val) +
     ((L - i.val + k : ℕ) : ℝ) ^ (-σ) * ω (z + i.val, z + L + k))

end InfiniteExterior

namespace FVExterior

open Filter InfiniteExterior

/-- The disorder law on the common array. -/
def μ (ν : Measure ℝ) : Measure Ω :=
  Measure.infinitePi fun _ => ν

def field {L : ℕ} (z : ℤ) (σ : ℝ) (i : Fin L) (ω : Ω) :=
  limsup (fun n => naturalCut z σ i n ω) atTop

def project (L : ℕ) (z : ℤ) (σ : ℝ) (ω : Ω) : ChainBoundary.Draw L :=
  (fun e => ω (z + e.1.val, z + e.2.val), fun i => field z σ i ω)

end FVExterior

namespace WeakUniqueness

open ChainBoundary BoundaryGap

abbrev Project (S : Type) := (L : ℕ) → ℤ → ℝ → S → Draw L

variable {S : Type}

/-- Mean spin at the origin with the specified exterior sign. -/
def originMag (P : Project S) (β σ : ℝ) (j : Selection) (outside : ℝ)
    (n : ℕ) (ω : S) : ℝ :=
  mag β σ (fun _ => outside) (j n) (P (BoundaryGap.size n) (left j n) σ ω)

/-- Difference between plus and minus exteriors on the same disorder. -/
def contrast (P : Project S) (β σ : ℝ) (j : Selection) (n : ℕ) (ω : S) :=
  originMag P β σ j 1 n ω - originMag P β σ j (-1) n ω

end WeakUniqueness


namespace FVGibbs

open Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open WeakUniqueness (contrast)

/-- Infinite configurations with the product topology. -/
abbrev Config := ℤ → Bool

/-- Spin laws with the weak topology. -/
abbrev State := ProbabilityMeasure Config

def spin (s : Config) (i : ℤ) : ℝ := if s i then 1 else -1

def word (s : Config) (w : List ℤ) : ℝ := (w.map (spin s)).prod

def code (p : State) (w : List ℤ) := ∫ s, word s w ∂(p : Measure Config)

def turn (s : Config) : Config := fun i => !(s i)

/-- The law after reversing all spin signs. -/
def reverse (p : State) : State := p.map turn

def extend {L : ℕ} (z : ℤ) (x : SpinChain.Spin L) : Config :=
  fun i => if z ≤ i then if h : (i - z).toNat < L then x ⟨(i - z).toNat, h⟩ else true else true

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

def up (i : ℤ) : Set Config := {s | s i = true}

/-- Gap on the one-site plus event between a law and its reversal. -/
def cylinderGap (p : State) (i : ℤ) : ℝ :=
  (p : Measure Config).real (up i) - (reverse p : Measure Config).real (up i)

/-- A weak subsequential limit along the same fixed plus exterior. -/
def IsLimit (β σ : ℝ) (j : Selection) (ω : Ω) (p : State) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun n => plus β σ j (u n) ω) atTop (𝓝 p)

def coeff (β σ : ℝ) (ω : Ω) (i j : ℤ) :=
  β * ((i - j).natAbs : ℝ) ^ (-σ) * ω (min i j, max i j)

/-- Partial local field, taking the same distance cutoff on both sides. -/
def trunc (β σ : ℝ) (ω : Ω) (i : ℤ) (m : ℕ) (s : Config) :=
  ∑ k ∈ Finset.range m,
    (coeff β σ ω i (i - (k + 1 : ℕ)) * spin s (i - (k + 1 : ℕ)) +
     coeff β σ ω i (i + (k + 1 : ℕ)) * spin s (i + (k + 1 : ℕ)))

def toggle (i : ℤ) (s : Config) : Config := Function.update s i (!(s i))

def localField (β σ : ℝ) (ω : Ω) (i : ℤ) (s : Config) :=
  limsup (fun r => trunc β σ ω i r s) atTop

def c (β σ : ℝ) (ω : Ω) (i : ℤ) (s : Config) :=
  1 / (1 + exp (2 * spin s i * localField β σ ω i s))

/-- Single-site detailed balance for every continuous observable. -/
def Balance (β σ : ℝ) (ω : Ω) (p : State) (i : ℤ) : Prop :=
  ∀ f : Config → ℝ, Continuous f →
    (∫ s, f s * c β σ ω i s ∂(p : Measure Config)) =
      ∫ s, f (toggle i s) * c β σ ω i s ∂(p : Measure Config)

def Fields (β σ : ℝ) (ω : Ω) (p : State) : Prop :=
  ∀ᵐ s ∂(p : Measure Config), ∀ i : ℤ,
    Tendsto (fun r => trunc β σ ω i r s) atTop (𝓝 (localField β σ ω i s))

abbrev Pattern (Λ : Finset ℤ) := Λ → Bool

def restrictSpin (Λ : Finset ℤ) (s : Config) : Pattern Λ := fun i => s i

def valSpin {Λ : Finset ℤ} (u : Pattern Λ) (i : Λ) : ℝ := if u i then 1 else -1

/-- An observable that depends only on the spins outside the finite region. -/
def Outside {X : Type} (Λ : Finset ℤ) (g : Config → X) : Prop :=
  ∀ s t, (∀ j ∉ Λ, s j = t j) → g s = g t

section Specification

variable (β σ : ℝ) (ω : Ω) (Λ : Finset ℤ)

def shells (i : ℤ) (r : ℕ) (f : ℤ → ℝ) :=
  ∑ k ∈ Finset.range r, (f (i - (k + 1 : ℕ)) + f (i + (k + 1 : ℕ)))

def exteriorTrunc (i : ℤ) (r : ℕ) (s : Config) : ℝ :=
  shells i r fun j => if j ∈ Λ then 0 else coeff β σ ω i j * spin s j

def exterior (i : ℤ) (s : Config) := limsup (fun r => exteriorTrunc β σ ω Λ i r s) atTop

def pairTerm (u : Pattern Λ) (i j : Λ) :=
  if i < j then coeff β σ ω i j * valSpin u i * valSpin u j else 0

def score (s : Config) (u : Pattern Λ) :=
  (∑ i : Λ, ∑ j : Λ, pairTerm β σ ω Λ u i j) +
    ∑ i : Λ, valSpin u i * exterior β σ ω Λ i s

/-- Conditional Gibbs probability of a pattern inside the region. -/
def gamma (s : Config) (u : Pattern Λ) :=
  exp (score β σ ω Λ s u) / ∑ v : Pattern Λ, exp (score β σ ω Λ s v)

/-- The conditional Gibbs equation against every integrable exterior test. -/
def DLR (p : State) : Prop :=
  ∀ (u : Pattern Λ) (g : Config → ℝ), Outside Λ g → Measurable g →
    Integrable g (p : Measure Config) →
      (∫ s, if restrictSpin Λ s = u then g s else 0 ∂(p : Measure Config)) =
        ∫ s, g s * gamma β σ ω Λ s u ∂(p : Measure Config)

end Specification

structure Gibbs (β σ : ℝ) (ω : Ω) (p : State) : Prop where
  fields : Fields β σ ω p
  balance : ∀ i, Balance β σ ω p i
  dlr : ∀ T, DLR β σ ω T p

/-- Deterministic exhaustion and origin gap on the common disorder space. -/
structure Witness (ν : Measure ℝ) (σ β : ℝ) (j : Selection) : Prop where
  middle : Middle j
  nested : Monotone (block j)
  exhaust : ∀ x : ℤ, ∃ N, ∀ n ≥ N, x ∈ block j n
  origin : ∀ n, left j n + (j n).val = 0
  gap : ∀ᶠ n in atTop, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ ν
  failure : ¬ ∀ᵐ ω ∂μ ν, Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0)


variable {σ : ℝ}

/-- For Gaussian disorder, the deterministic exhaustion witnesses a mean-square
gap at every step and distinct Gibbs subsequential limits with the plus exterior.
Almost surely the one-site means oscillate simultaneously at all sites. -/
theorem gaussian (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ β > B, ∃ j : Selection,
      Witness (gaussianReal 0 1) σ β j ∧
      (∀ n, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ (gaussianReal 0 1)) ∧
      (∀ᵐ ω ∂μ (gaussianReal 0 1),
        (∃ p : State, IsLimit β σ j ω p ∧ Gibbs β σ ω p ∧ reverse p ≠ p ∧
          IsLimit β σ j ω (reverse p) ∧ Gibbs β σ ω (reverse p)) ∧
        (∀ i : ℤ, ¬ Tendsto (fun n => cylinderGap (plus β σ j n ω) i) atTop (𝓝 0)) ∧
        ∀ i : ℤ,
          limsup (fun n => code (plus β σ j n ω) [i]) atTop =
            -liminf (fun n => code (plus β σ j n ω) [i]) atTop ∧
          0 < limsup (fun n => code (plus β σ j n ω) [i]) atTop) := by
  sorry

end FVGibbs

namespace Disorder

open Filter FVExterior BoundaryGap FVGibbs
open WeakUniqueness (contrast)
universe u

/-- For any centred law of finite positive variance the squared-overlap infimum
tends to one jointly in length and inverse temperature. Atomless laws give
uniformity over lengths. At low temperature a deterministic exhaustion witnesses
a persistent boundary contrast and an asymmetric subsequential Gibbs state.
Symmetry gives the reversed limit and oscillation at every site. -/
theorem finite_variance {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ : ℝ}
    (h₂ : Integrable (fun x : ℝ => x^2) ν)
    (hm : (∫ x, x ∂ν) = 0) (hvar : 0 < Var[id; ν]) (hs : 1/2 < σ) (hu : σ < 1) :
    (∀ per : Bool, Tendsto (fun b : ℝ × ℕ => sInf (FVOrder.values.{u} ν per σ b.1 b.2))
      atTop (𝓝 1)) ∧
    (NullSingletonClass ν → ∀ ε : ℝ, 0 < ε → ∀ᶠ β in atTop,
      ∀ L : ℕ, 0 < L → ∀ per : Bool, dist (sInf (FVOrder.values.{u} ν per σ β L)) 1 < ε) ∧
    (∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∃ j : Selection,
      Monotone (block j) ∧ (∀ i : ℤ, ∃ N, ∀ n ≥ N, i ∈ block j n) ∧
      (∀ n, left j n + ((j n).val : ℤ) = 0) ∧
      (∀ᶠ n in atTop, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ ν) ∧
      (¬ TendstoInMeasure (μ ν) (contrast project β σ j) atTop (fun _ => 0)) ∧
      ∀ᵐ ω ∂μ ν, (∀ i : ℤ, ¬ Tendsto
        (fun n => cylinderGap (plus β σ j n ω) i) atTop (𝓝 0)) ∧
        (∃ p : State, IsLimit β σ j ω p ∧ Gibbs β σ ω p ∧ reverse p ≠ p ∧
          Gibbs β σ ω (reverse p) ∧
          (ν.map (fun x : ℝ => -x) = ν → IsLimit β σ j ω (reverse p))) ∧
        (ν.map (fun x : ℝ => -x) = ν → ∀ i : ℤ,
          limsup (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop =
            -liminf (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop ∧
          0 < limsup (fun n => ∫ s, spin s i ∂(plus β σ j n ω : Measure Config)) atTop)) := by
  sorry

end Disorder


/-! ## Conditional site means after a joint weak limit -/

namespace FVChaos

/-- The one-coordinate disorder law is symmetric about zero. -/
def Symmetric (ν : Measure ℝ) : Prop := ν.map (fun x : ℝ => -x) = ν

end FVChaos

namespace FVGibbs.Metastate

open FVExterior BoundaryGap
open InfiniteExterior (Ω)

abbrev JointLaw := ProbabilityMeasure (Ω × State)

/-- Spin laws that differ from their reversals. -/
def Asym : Set State := {p | reverse p ≠ p}

end FVGibbs.Metastate

namespace FVGibbs.Metastate.Sites

open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
variable {u : ℕ → ℕ} {ρ : JointLaw}

/-- For each fixed joint weak limit a probability kernel disintegrates the
joint law over the disorder. The same asymmetric mass `a ≥ 1/2` and the
same site-wise conclusions hold for every such disintegration. Joint weak
convergence is expressed by integrals of all bounded continuous tests. -/
theorem disintegration_statistics (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hb : 0 < β)
    (w : Witness ν σ β j) (hu : StrictMono u)
    (ht : ∀ f : BoundedContinuousFunction (Ω × State) ℝ,
      Tendsto (fun n => ∫ z, f z ∂((μ ν).map (fun ω => (ω, plus β σ j (u n) ω))))
        atTop (𝓝 (∫ z, f z ∂(ρ : Measure (Ω × State))))) :
    ∃ a : ℝ≥0∞, 1/2 ≤ a ∧
      (∃ κ : Kernel Ω State, IsMarkovKernel κ ∧ μ ν ⊗ₘ κ = (ρ : Measure (Ω × State))) ∧
      ∀ κ : Kernel Ω State, IsMarkovKernel κ → μ ν ⊗ₘ κ = (ρ : Measure (Ω × State)) →
        ∀ᵐ ω ∂μ ν, κ ω Asym = a ∧
          (∀ᵐ p ∂κ ω, Gibbs β σ ω p ∧
            ∀ i : ℤ, code p [i] ≠ 0 ↔ reverse p ≠ p) ∧
          ∀ i : ℤ, κ ω {p | code p [i] ≠ 0} = a ∧
            (FVChaos.Symmetric ν →
              κ ω {p | 0 < code p [i]} = a/2 ∧ κ ω {p | code p [i] < 0} = a/2) := by
  sorry

end FVGibbs.Metastate.Sites


/-! ## Deterministic code priors at fixed low temperature -/

namespace ChainBoundary

open SpinChain

def flip (L : ℕ) : Equiv.Perm (Spin L) :=
  ⟨fun x i => !(x i), fun x i => !(x i),
    fun x => funext fun i => Bool.not_not (x i), fun x => funext fun i => Bool.not_not (x i)⟩

end ChainBoundary

namespace FVTerminal

open SpinChain
variable {L : ℕ}

abbrev Draw (L : ℕ) := Edge L → ℝ

def gibbs (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (g : Draw L) : Spin L → ℝ :=
  Covariance.law p (energy per σ g) β

end FVTerminal

namespace PriorCode

open SpinChain FVTerminal
variable {L m : ℕ}

/-- Unnormalized spin overlap. -/
def raw (x y : Spin L) : ℝ := ∑ i : Fin L, site (x, y) i

/-- Plant a bit on the second site of each early consecutive pair. -/
def plant (c : Spin m → Spin L) (x : Spin m) (i : Fin L) : Bool :=
  if h : i.val / 2 < m then
    if i.val % 2 = 0 then true else x ⟨i.val / 2,h⟩
  else c x i

def gain := ∫ x : ℝ, |x| ∂gaussianReal 0 1

def square (σ : ℝ) (n : ℕ) := ((n : ℝ) ^ (-σ)) ^ 2

def scale (σ : ℝ) := ((2 : ℕ) : ℝ) * (1 + ∑' n, square σ n)

def thermal (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (g : Draw L) :=
  Covariance.mean (gibbs per β σ p g) (energy per σ g)

end PriorCode

namespace LegacyCode

open SpinChain PriorCode FiniteField
variable {L : ℕ}

def count (L : ℕ) := ⌊exp (L/100)⌋₊
abbrev Index (L : ℕ) := Fin (count L)

def path (x : Spin L) (i : Fin L) : Bool :=
  if h : 0 < i.val then
    decide (x ⟨i.val - 1, lt_trans (Nat.sub_lt h (Nat.succ_pos 0)) i.isLt⟩ = x i)
  else x i

def Separate (x y : Spin L) : Prop :=
  |raw x y| < (L : ℝ) / 4 ∧ |raw (path x) (path y)| < (L : ℝ) / 4

/-- Base words separated in spin and path coordinates, with all short
bond labels available. One such design is chosen per length. -/
structure Design (L : ℕ) where
  large : 128 ≤ L
  base : Index L → Spin L
  apart : ∀ i j, i ≠ j → Separate (base i) (base j)
  pick : Spin (L/128) → Index L
  label : Index L → Spin (L/128)
  left : Function.LeftInverse label pick

def Design.word (D : Design L) (i : Index L) :=
  plant (fun _ => D.base i) (D.label i)

def stepEdge (i : Fin L) : Edge L :=
  (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, i)

def different (x y : Spin L) :=
  Finset.univ.filter fun i : Fin L => 0 < i.val ∧ bond x (stepEdge i) ≠ bond y (stepEdge i)

namespace Design

open ChainBoundary (flip)
variable (D : Design L)

/-- Ordinary and spin-reversal-symmetric versions of the same code prior. -/
def pool := Finset.univ.image D.word

def support (rev : Bool) := if rev then D.pool ∪ D.pool.image (flip L) else D.pool

def weight (rev : Bool) (x : Spin L) : ℝ := if x ∈ D.support rev then 1 else 0

include D in
theorem indices : (Finset.univ : Finset (Index L)).Nonempty :=
  ⟨D.pick (fun _ => false),Finset.mem_univ _⟩

def maximum (per : Bool) (σ : ℝ) (g : Edge L → ℝ) :=
  Finset.univ.sup' D.indices (fun i => energy per σ g (D.word i))

end Design

/-- A single code design at every length at least 128 gives the two
prior supports, both separation properties, linear expected maximum and
thermal energy, and the fixed-temperature probability lower bound. -/
theorem appendix :
    ∃ P : ∀ L, 128 ≤ L → Design L,
      ∀ L (hL : 128 ≤ L), let D := P L hL
      (Function.Injective D.word ∧
        (D.support false).card = ⌊exp (L/100)⌋₊ ∧
        (D.support true).card = 2*⌊exp (L/100)⌋₊ ∧
        (∀ i, D.weight false (ChainBoundary.flip L (D.word i)) = 0) ∧
        (∀ x, D.weight true (ChainBoundary.flip L x) = D.weight true x)) ∧
      (∀ i j, i ≠ j →
        |overlap (D.word i,D.word j)| < 1/2 ∧
        L-1 ≤ 4 * (different (D.word i) (D.word j)).card ∧
        ∀ per σ, (L:ℝ)-1 ≤ ∫ g,
          (energy per σ g (D.word i) - energy per σ g (D.word j))^2 ∂std (Edge L)) ∧
      ∀ per σ, gain * L / 256 ≤ (∫ g, D.maximum per σ g ∂std (Edge L)) ∧
        ∀ β ≥ 512 / gain, ∀ rev,
          gain * L / 512 ≤ (∫ g, thermal per β σ (D.weight rev) g ∂std (Edge L)) ∧
          (1/2 < σ → gain / (1024 * scale σ * β) ≤
            SpinChain.expect per β σ (D.weight rev)
              (fun w => if |overlap w| < 1/2 then 1 else 0)) := by
  sorry

end LegacyCode
