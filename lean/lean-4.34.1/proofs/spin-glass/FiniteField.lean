module

public import GaussianMeasure
public import Covariance
public import Scales
@[expose] public section

/-!
# Common interface for finite spin images

The image of a label need not be injective. The prior, rather than the
image, indexes the sums, so arbitrary degeneracies cost no extra work.
-/

namespace FiniteField

open MeasureTheory Real
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I]

def std (I : Type) [Fintype I] : Measure (I → ℝ) :=
  GaussianMeasure.product 0 1

instance std_prob : IsProbabilityMeasure (std I) := by
  unfold std GaussianMeasure.product
  infer_instance

def q (A : U → I → ℝ) (u v : U) : ℝ :=
  ∑ i, A v i * A u i

def tilt (p : U → ℝ) (A : U → I → ℝ) (v : ℝ) (x : I → ℝ) : U → ℝ :=
  Covariance.law p (fun u => ∑ i, x i * A u i) v

def pair (w : U → ℝ) (f : U × U → ℝ) : ℝ :=
  Covariance.mean (Covariance.base w w) f

def negQ (A : U → I → ℝ) (z : U × U) : ℝ :=
  max (-(q A z.1 z.2)) 0

def Signed : Prop :=
  ∀ {U I : Type} [Fintype U] [Fintype I] [DecidableEq I]
    (p : U → ℝ) (A : U → I → ℝ), (∀ u, 0 ≤ p u) → (∑ u, p u = 1) →
    (∀ u, ∑ i, (A u i)^2 ≤ 1) → ∀ {v a : ℝ}, 0 < v → 0 ≤ a →
    (∫ x, Covariance.free (tilt p A v x) (tilt p A v x) (q A) a ∂std I) ≤ 12*a^2/v

def Positive : Prop :=
  ∀ {U I : Type} [Fintype U] [Fintype I] [DecidableEq I]
    (p : U → ℝ) (A : U → I → ℝ), (∀ u, 0 ≤ p u) → (∑ u, p u = 1) →
    (∀ u, ∑ i, (A u i)^2 ≤ 1) → ∀ {v : ℝ}, 0 < v →
    (∫ x, pair (tilt p A v x) (negQ A) ∂std I) ≤ Scales.D v

end
end FiniteField
