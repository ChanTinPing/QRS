module

public import SpinChain
@[expose] public section

/-!
# Independent Gaussian occurrences of the same edge

Coordinates are indexed by edge and level. This is an equality in law
of the entire vector, including identically zero and unused entries.
-/

namespace HEA
open MeasureTheory ProbabilityTheory Real FiniteField GaussianFloor SpinChain
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K]

def aggregate (a : I → K → ℝ) : GaussianFloor.Field (I × K) →L[ℝ] GaussianFloor.Field I :=
  ContinuousLinearMap.pi fun i =>
    ∑ k : K, a i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (i,k)

omit [Fintype I] in
theorem aggregate_apply (a : I → K → ℝ) (g : GaussianFloor.Field (I × K)) (i : I) :
    aggregate a g i = ∑ k : K, a i k * g (i,k) := by
  simp [aggregate, sum_apply]

omit [Fintype I] in
private theorem on_single [DecidableEq I] [DecidableEq K]
    (a : I → K → ℝ) (i : I) (k : K) :
    aggregate a (Pi.single (i,k) 1) = a i k • Pi.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · subst j
    rw [aggregate_apply, Finset.sum_eq_single k]
    · simp
    · intro m _ hm
      rw [Pi.single_eq_of_ne (show (i,m) ≠ (i,k) by simp [hm]), mul_zero]
    · simp
  · rw [aggregate_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
    exact Finset.sum_eq_zero fun m _ => by
      rw [Pi.single_eq_of_ne (show (j,m) ≠ (i,k) by simp [h]), mul_zero]

private theorem scalar (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-(L 1 : ℂ)^2 / 2) := by
  have he : charFunDual (gaussianReal 0 1) L = charFun (gaussianReal 0 1) (L 1) := by
    rw [charFunDual_apply, charFun_apply_real]
    congr 1
    funext x
    have hx : L x = L 1 * x := by
      simpa [smul_eq_mul, mul_comm] using L.map_smul x (1 : ℝ)
    rw [hx, Complex.ofReal_mul]
  rw [he, charFun_gaussianReal]
  simp
  ring_nf

private theorem standard [DecidableEq I] (L : StrongDual ℝ (GaussianFloor.Field I)) :
    charFunDual (std I) L = ∏ i, Complex.exp (-(L (Pi.single i 1) : ℂ)^2 / 2) := by
  unfold std GaussianMeasure.product
  rw [charFunDual_pi]
  exact Finset.prod_congr rfl fun i _ => scalar _

theorem aggregate_law {a : I → K → ℝ} {c : I → ℝ}
    (hc : ∀ i, c i ^ 2 = ∑ k, a i k ^ 2) :
    (std (I × K)).map (aggregate a) = (std I).map (diag c) := by
  classical
  have hh (i : I) : diag c (Pi.single i 1) = c i • Pi.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i
    · subst j; simp [diag_apply]
    · simp [diag_apply, Pi.single_eq_of_ne h]
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_map, standard, standard, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.comp_apply, on_single, hh, map_smul, smul_eq_mul,
    Complex.ofReal_mul, mul_pow, ← Complex.exp_sum]
  have he : (c i : ℂ)^2 = ∑ k, (a i k : ℂ)^2 := by exact_mod_cast hc i
  rw [he, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_div]

def size (n : ℕ) := 2^n

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

abbrev Noise (n : ℕ) := Edge (size n) × Fin n

variable {n : ℕ}

def step (β σ : ℝ) (k : ℕ) : ℝ := β * (size k : ℝ)^(-σ)

def layer (β σ : ℝ) (e : Edge (size n)) (k : Fin n) :=
  if e.1 < e.2 ∧ e.1.val / size (k.val+1) = e.2.val / size (k.val+1)
  then step β σ (k.val+1) else 0

def amp (β σ : ℝ) (e : Edge (size n)) := √(∑ k : Fin n, layer β σ e k ^ 2)

theorem amp_sq (β σ : ℝ) (e : Edge (size n)) :
    amp β σ e ^ 2 = ∑ k : Fin n, layer β σ e k ^ 2 :=
  sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Each nonzero coordinate occurs exactly once: two sites have the
same quotient by the block size exactly when they share a dyadic block.
Level index zero represents the first nontrivial level, of size two. -/
def exponent (β σ : ℝ) (g : Noise n → ℝ) (x : Spin (size n)) : ℝ :=
  ∑ k : Fin n, ∑ e : Edge (size n), layer β σ e k * g (e,k) * bond x e

def expect (β σ : ℝ) (n : ℕ) (f : Spin (size n) × Spin (size n) → ℝ) : ℝ :=
  ∫ g, pair (Covariance.law (fun _ => 1) (exponent β σ g) 1) f ∂std (Noise n)

theorem reduction (β σ : ℝ) (f : Spin (size n) × Spin (size n) → ℝ) :
    expect β σ n f = annealed (fun _ => 1) bond (amp β σ) f := by
  let F := fun u : GaussianFloor.Field (Edge (size n)) => pair (tilt (fun _ => 1) bond 1 u) f
  have hm : Measurable F := pair_measurable _ _ _
  have he (g : Noise n → ℝ) : exponent β σ g =
      fun x => ∑ e, aggregate (layer β σ) g e * bond x e := by
    funext x
    unfold exponent
    rw [Finset.sum_comm]
    simp only [aggregate_apply, Finset.sum_mul]
  unfold expect
  simp only [he]
  change (∫ g, F (aggregate (layer β σ) g) ∂std (Noise n)) =
    ∫ g, F (diag (amp β σ) g) ∂std (Edge (size n))
  rw [← integral_map (aggregate _).continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    aggregate_law (amp_sq β σ),
    integral_map (diag _).continuous.measurable.aemeasurable hm.aestronglyMeasurable]

end
end HEA
