module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Gram comparison for a common linear insertion

A linear map sends input mass columns to output mass columns. Symmetric
compatibility matrices define logarithmic energies on centered lists
and selected likelihood energies on calibrated lists. Two positive
semidefinite tests certify nonexpansion. With a terminal guard and the
stated nondegeneracy hypotheses, a bounded comparison on finite
experiments also forces the matrix order.
-/

noncomputable section
open Finset Matrix Real Filter Topology
open scoped Topology
namespace Response.QRS.Gram

/-- The likelihood term, extended at zero by Lean's real logarithm convention. -/
def entropy (x : ℝ) := x * Real.log x

variable {X ι : Type} [Fintype ι]

def cross (K : X → X → ℝ) (c : ι → ℝ) (x y : ι → X) :=
  ∑ i, ∑ j, c i * c j * K (x i) (y j)

def energy (K : X → X → ℝ) (c : ι → ℝ) (x : ι → X) := cross K c x x

section
variable {X : Type}

/-- Cost for two raw records with positive compatibility. -/
def logCost (b : X → X → ℝ) (x y : X) := -Real.log (b x y)
end

section
variable {I : Type} [Fintype I]

/-- The bilinear compatibility of two signed real columns. -/
def form (A : Matrix I I ℝ) (p q : I → ℝ) := p ⬝ᵥ (A *ᵥ q)

variable {B : Matrix I I ℝ}

/-- A symmetric matrix with a unit anchor has a positive semidefinite
residual precisely when it is nonpositive on the anchor's orthogonal
hyperplane, for orthogonality in the matrix's bilinear form. -/
theorem anchor_iff {e : I → ℝ} (sym : B.IsSymm) (unit : form B e e = 1) :
    (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef ↔
      ∀ z, form B z e = 0 → form B z z ≤ 0 := by
  sorry
end

section
variable {X ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
variable {A B : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ} {r : ℝ}

def retained (M : Matrix J I ℝ) (p : I → ℝ) := ∑ j, (M *ᵥ p) j

def update (M : Matrix J I ℝ) (p : I → ℝ) :=
  (retained M p)⁻¹ • (M *ᵥ p)

def likelihoodCost (A : Matrix I I ℝ) (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ)
    (i j : ι) := entropy (form A (p i) (p j) / form A (x (g i)) (x (g j)))

/-- The two matrix tests imply nonexpansion of the raw energy on finite
signed lists with zero total coefficient and the stated positive diagonals
and orientations. -/
theorem raw_response (pull : Mᵀ * C * M = r • B) (hr : 0 < r)
    (e : I → ℝ) (out : (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef)
    (loss : (B-A).PosSemidef) (p : ι → I → ℝ)
    (hs : ∀ i, 0 < form B (p i) e)
    (hp : ∀ i, 0 < form A (p i) (p i)) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ energy (logCost (form A)) c p := by
  sorry

/-- Conditional selection multiplies each weight by its relative retained
mass. The new weights form a probability law with the updated prior as mean. -/
theorem response_balance (m : ∀ j k, 0 ≤ M j k)
    (p : ι → I → ℝ) (x : I → ℝ) (w : ι → ℝ)
    (pp : ∀ i k, 0 ≤ p i k) (hw : ∀ i, 0 ≤ w i) (cal : ∀ k, ∑ i, w i * p i k = x k)
    (hx : 0 < retained M x) :
    let d := fun i => w i * (retained M (p i) / retained M x)
    (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = 1 ∧ ∀ j, ∑ i, d i * update M (p i) j = update M x j := by
  sorry

/-- For calibrated lists with nonnegative prior and posterior columns,
the selected output energy is nonnegative and no larger than the input
energy. Reweighting takes place separately within each prior label. -/
theorem response_energy (pull : Mᵀ * C * M = r • B) (hr : 0 < r)
    (m : ∀ j k, 0 ≤ M j k) (e : I → ℝ)
    (out : (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef)
    (loss : (B-A).PosSemidef)
    (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ) (c : ι → ℝ)
    (pp : ∀ i k, 0 ≤ p i k) (xx : ∀ y k, 0 ≤ x y k)
    (cal : ∀ k, ∀ F : X → ℝ, ∑ i, c i * p i k * F (g i) = 0)
    (hp : ∀ i, 0 ≤ form A (p i) (p i)) (hx : ∀ y, 0 < form A (x y) (x y)) :
    let E := energy (likelihoodCost C g (update M ∘ p) (update M ∘ x))
      (fun i => c i * (retained M (p i) / retained M (x (g i)))) id
    0 ≤ E ∧ E ≤ energy (likelihoodCost A g p x) c id := by
  sorry
end

section
variable {I J : Type} [Fintype I] [Fintype J]

/-- One local certificate in unnormalized units. -/
structure Step (A : Matrix I I ℝ) (B : Matrix J J ℝ) (M : Matrix J I ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  order : (Mᵀ * B * M - r • A).PosSemidef

/-- One geometric check on the final space only. -/
def Guard (B : Matrix J J ℝ) (s : J → ℝ) := (vecMulVec s s - B).PosSemidef
end

namespace Scale
variable {I J : Type} [Fintype I] [Fintype J]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {r : ℝ}

def q (A : Matrix I I ℝ) (z : I → ℝ) : ℝ := z ⬝ᵥ (A *ᵥ z)

def mixed (A : Matrix I I ℝ) (y z : I → ℝ) : ℝ :=
  y ⬝ᵥ (A *ᵥ z) + z ⬝ᵥ (A *ᵥ y)

/-- For symmetric matrices, a positive scale exists exactly when the
output pullback is nonnegative on the input nonnegative cone, provided
the input has a positive direction and the pullback a negative one. -/
theorem step_iff (M : Matrix J I ℝ) (a : A.IsHermitian) (c : C.IsHermitian)
    (ha : ∃ z, 0 < q A z) (hp : ∃ z, q (Mᵀ*C*M) z < 0) :
    (∃ r, Step A C M r) ↔ (∀ z, 0 ≤ q A z → 0 ≤ q (Mᵀ*C*M) z) := by
  sorry

end Scale

namespace Probe
open Scale

variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ}
variable {x v : I → ℝ} {s : J → ℝ} {u c : ι → ℝ}

def alpha (A : Matrix I I ℝ) (x y : I → ℝ) := mixed A y x / (2*q A x)

def point (x v : I → ℝ) (t : ℝ) := x+t • v

/-- Each direction may choose its own constant. Within that direction,
test all centered finite lists but only arbitrarily near x. -/
def LocalRaw (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (x : I → ℝ) : Prop :=
  ∀ v, alpha A x v = 0 → ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] (u c : ι → ℝ),
    (∑ i, c i) = 0 → ∀ᶠ z in 𝓝[≠] (0:ℝ),
      energy (logCost (form C)) c (fun i => M *ᵥ point x v (u i*z)) ≤
      K * energy (logCost (form A)) c (fun i => point x v (u i*z))

/-- The global comparison on positive oriented input records. -/
def Raw (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (s : J → ℝ) (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → I → ℝ) (c : ι → ℝ), (∑ i, c i) = 0 →
    (∀ i j, 0 < p i j) → (∀ i, 0 < form A (p i) (p i)) →
    (∀ i, 0 < (M *ᵥ p i) ⬝ᵥ s) →
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ K * energy (logCost (form A)) c p

/-- A finite amplification bound on all admissible raw lists is equivalent
to a positive matrix comparison scale, under the terminal guard and the
positive base-point and negative pullback hypotheses. -/
theorem raw_iff_step (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (hs : 0 < (M *ᵥ x) ⬝ᵥ s) (xp : ∀ j, 0 < x j) :
    (∃ K, Raw A C M s K) ↔ ∃ r, Step A C M r := by
  sorry

/-- Even a bound allowed to vary by line near the base point yields
global nonexpansion on the stated endpoint domain. -/
theorem LocalRaw.contracts (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (L : LocalRaw A C M x) (p : ι → I → ℝ) (hs : ∀ i, 0 < (M *ᵥ p i) ⬝ᵥ s)
    (hp : ∀ i, 0 < form A (p i) (p i)) (hc : ∑ i, c i = 0) :
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ energy (logCost (form A)) c p := by
  sorry

def price (A : Matrix I I ℝ) (x : I → ℝ) (p : ι → I → ℝ) (c : ι → ℝ) :=
  ∑ i, ∑ j, c i * c j * entropy (form A (p i) (p j) / q A x)

def weights (M : Matrix J I ℝ) (x : I → ℝ) (p : ι → I → ℝ) (c : ι → ℝ) :=
  fun i => c i * (retained M (p i) / retained M x)

def law (x : I → ℝ) : Prop := (∀ k, 0 < x k) ∧ ∑ k, x k = 1

def experiment (x : I → ℝ) (p : ι → I → ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, law (p i)) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ k, ∑ i, w i * p i k = x k

/-- Bounded comparison of pairs of calibrated finite experiments at one common positive prior. -/
def Trials (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (x : I → ℝ)
    (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → I → ℝ) (w₀ w₁ : ι → ℝ),
    experiment x p w₀ → experiment x p w₁ →
    price C (update M x) (update M ∘ p) (weights M x p (w₁-w₀)) ≤
      K * price A x p (w₁-w₀)

/-- Under the stated nondegeneracy and positivity hypotheses a bounded
comparison for every finite calibrated experiment pair at one fixed prior
is equivalent to a positive matrix comparison scale. -/
theorem trials_iff_step (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (mm : ∀ j i, 0 ≤ M j i) (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x)
    (pn : ∃ z, q (Mᵀ*C*M) z < 0) (xp : law x) (ha : ∀ y, law y → 0 ≤ q A y) :
    (∃ K, Trials A C M x K) ↔ ∃ r, Step A C M r := by
  sorry

end Probe
end Response.QRS.Gram
