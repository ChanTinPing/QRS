module

public import GaussianShift
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

/-!
# Finite thermal derivatives and replica exchange

In the setting of `sec:pair`, we differentiate the finite log partition exactly
and compare the resulting mixed trace and the two-replica expressions.
The Gaussian interpolation formula and integration by parts are outside
the scope of this file. We verify the algebra on their thermal side.
-/

open Real GaussianShift
namespace Covariance

variable {S U V I : Type*} [Fintype S] [Fintype U] [Fintype V] [Fintype I]

noncomputable def mean (P f : S → ℝ) : ℝ := ∑ i, P i * f i

noncomputable def cov (P f g : S → ℝ) : ℝ :=
  mean P (fun i => f i * g i) - mean P f * mean P g

noncomputable def ray (p g : S → ℝ) (t : ℝ) (i : S) : ℝ := p i * exp (t * g i)

noncomputable def norm (p g : S → ℝ) (t : ℝ) : ℝ := ∑ i, ray p g t i

noncomputable def law (p g : S → ℝ) (t : ℝ) (i : S) : ℝ :=
  ray p g t i / norm p g t

theorem norm_pos {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i ≠ 0)
    (g : S → ℝ) (t : ℝ) : 0 < norm p g t :=
  partition_pos_aux hp h (fun i => t * g i)

theorem law_total {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i ≠ 0)
    (g : S → ℝ) (t : ℝ) : ∑ i, law p g t i = 1 := by
  simp only [law, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (norm_pos hp h g t).ne'

theorem law_zero {p : S → ℝ} (h : ∑ i, p i = 1) (g : S → ℝ) :
    law p g 0 = p := by
  funext i
  simp only [law, norm, ray, zero_mul, exp_zero, mul_one, h, div_one]

theorem mean_law (p f g : S → ℝ) (t : ℝ) :
    mean (law p g t) f = mean (ray p g t) f / norm p g t := by
  unfold mean law
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype S] in
theorem ray_diff (p g : S → ℝ) (i : S) (t : ℝ) :
    HasDerivAt (fun s => ray p g s i) (ray p g t i * g i) t := by
  unfold ray
  exact (((hasDerivAt_mul_const (x := t) (g i)).exp).const_mul _).congr_deriv
    (mul_assoc _ _ _).symm

theorem norm_diff (p g : S → ℝ) (t : ℝ) :
    HasDerivAt (norm p g) (mean (ray p g t) g) t :=
  HasDerivAt.fun_sum fun i _ => ray_diff p g i t

theorem log_diff {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i ≠ 0)
    (g : S → ℝ) (t : ℝ) :
    HasDerivAt (fun s => log (norm p g s)) (mean (law p g t) g) t := by
  rw [mean_law]
  exact (norm_diff p g t).log (norm_pos hp h g t).ne'

/-- Differentiating a normalized finite mean inserts a covariance. -/
theorem mean_diff {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i ≠ 0)
    (f g : S → ℝ) (t : ℝ) :
    HasDerivAt (fun s => mean (law p g s) f) (cov (law p g t) f g) t := by
  have hnum : HasDerivAt (fun s => mean (ray p g s) f)
      (mean (ray p g t) (fun i => f i * g i)) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact ((ray_diff p g i t).mul_const (f i)).congr_deriv (by ring)
  simp only [cov, mean_law]
  have hn := (norm_pos hp h g t).ne'
  exact (hnum.div (norm_diff p g t) hn).congr_deriv (by field_simp)

/-- Thermal part of the second derivative in the interaction parameter. -/
theorem log_second {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i ≠ 0)
    (g : S → ℝ) (t : ℝ) :
    deriv (deriv (fun s => log (norm p g s))) t = cov (law p g t) g g := by
  rw [show deriv (fun s => log (norm p g s)) = fun s => mean (law p g s) g
    from funext fun s => (log_diff hp h g s).deriv]
  exact (mean_diff hp h g g t).deriv

/-- The mixed derivative at any fixed background weights. -/
noncomputable def mixed (p f g : S → ℝ) : ℝ :=
  deriv (fun y => deriv (fun x => log (∑ i, p i * exp (y * g i + x * f i))) 0) 0

theorem first_partial {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i ≠ 0)
    (f g : S → ℝ) (y : ℝ) :
    HasDerivAt (fun x => log (∑ i, p i * exp (y * g i + x * f i))) (mean (law p g y) f) 0 := by
  have hpy : ∀ i, 0 ≤ ray p g y i := fun i => mul_nonneg (hp i) (exp_pos _).le
  have hy := log_diff hpy (norm_pos hp hn g y).ne' f 0
  have he : law (ray p g y) f 0 = law p g y := by
    funext i
    simp only [law, norm, ray, zero_mul, exp_zero, mul_one]
  rw [he] at hy
  simpa only [norm, ray, exp_add, mul_assoc] using hy

theorem mixed_eq {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (f g : S → ℝ) : mixed p f g = cov p f g := by
  have hn : ∑ i, p i ≠ 0 := by rw [h]; exact one_ne_zero
  unfold mixed
  simp_rw [fun y => (first_partial hp hn f g y).deriv]
  rw [(mean_diff hp hn f g 0).deriv, law_zero h g]

/-- Subtracting separate log normalizers leaves the mixed derivative unchanged.
Only the first one needs a derivative for this order of differentiation. -/
theorem mixed_normalized {p : S → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1)
    (f g : S → ℝ) (L R : ℝ → ℝ) {b : ℝ} (hL : HasDerivAt L b 0) :
    deriv (fun y => deriv (fun x =>
      log (∑ i, p i * exp (y * g i + x * f i)) - L x - R y) 0) 0 = mixed p f g := by
  have hn : ∑ i, p i ≠ 0 := by rw [h]; exact one_ne_zero
  have hx (y : ℝ) :
      deriv (fun x => log (∑ i, p i * exp (y * g i + x * f i)) - L x - R y) 0 =
        mean (law p g y) f - b :=
    (((first_partial hp hn f g y).sub hL).sub_const (R y)).deriv
  simp_rw [hx]
  rw [((mean_diff hp hn f g 0).sub_const b).deriv, law_zero h g, mixed_eq hp h]

/-! ## Two independent replicas -/

noncomputable def rep (P : S → ℝ) (F : S → S → ℝ) : ℝ :=
  ∑ x, ∑ y, P x * P y * F x y

theorem rep_mul (P f g : S → ℝ) :
    rep P (fun x y => f x * g y) = mean P f * mean P g := by
  unfold rep mean
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem rep_left {P : S → ℝ} (h : ∑ x, P x = 1) (f : S → ℝ) :
    rep P (fun x _ => f x) = mean P f := by
  simpa only [mean, mul_one, h] using rep_mul P f (fun _ => 1)

theorem rep_swap (P : S → ℝ) (F : S → S → ℝ) :
    rep P (fun x y => F y x) = rep P F := by
  unfold rep
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rep_sym (P : S → ℝ) (F : S → S → ℝ) :
    rep P F = rep P (fun x y => (F x y + F y x) / 2) := by
  have h : rep P (fun x y => (F x y + F y x) / 2) =
      (rep P F + rep P (fun x y => F y x)) / 2 := by
    simp only [rep, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h, rep_swap]
  ring

/-- Polarized two-replica identity for a general finite law. -/
theorem cov_rep {P : S → ℝ} (h : ∑ x, P x = 1) (f g : S → ℝ) :
    cov P f g = rep P (fun x y => (f x - f y) * (g x - g y)) / 2 := by
  unfold cov
  rw [← rep_left h (fun x => f x * g x), ← rep_mul]
  rw [rep_sym P (fun x _ => f x * g x), rep_sym P (fun x y => f x * g y)]
  simp only [rep, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## Interaction tables and the mixed trace -/

noncomputable def overlap (q : U → V → ℝ) (x : U × V) : ℝ := q x.1 x.2

noncomputable def delta (q : U → V → ℝ) (x y : U × V) : ℝ :=
  (overlap q x + overlap q y) - (q x.1 y.2 + q y.1 x.2)

noncomputable def weight (q : U → V → ℝ) (H : ℝ → ℝ) (x y : U × V) : ℝ :=
  H (overlap q x + overlap q y) * delta q x y

noncomputable def score (q : U → V → ℝ) (x y : U × V) : ℝ :=
  2 * overlap q x - q y.1 x.2 - q x.1 y.2

/-- The unweighted thermal integration-by-parts expression in `eq:ibp`. -/
theorem score_rep (P : U × V → ℝ) (q : U → V → ℝ) :
    rep P (score q) = rep P (delta q) := by
  rw [rep_sym P (score q)]
  congr 1
  funext x y
  unfold score delta
  ring

/-- Weighted thermal expression after integration by parts in `eq:weighted`. -/
theorem weighted_score {P : U × V → ℝ} (h : ∑ x, P x = 1) (q : U → V → ℝ) :
    -rep P (fun x y => (1 - overlap q x) * score q x y) =
      cov P (overlap q) (overlap q) - rep P (weight q (fun t => 2 - t)) / 2 := by
  rw [cov_rep h, rep_sym P (fun x y => (1 - overlap q x) * score q x y)]
  simp only [rep, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold score weight delta
  ring

/-- Each coordinate direction is scaled by the same field strength. -/
noncomputable def trace (P : U × V → ℝ) (A : U → I → ℝ) (B : V → I → ℝ) (lam : ℝ) : ℝ :=
  ∑ i, mixed P (fun x => lam * A x.1 i) (fun x => lam * B x.2 i)

theorem trace_eq {P : U × V → ℝ} (hp : ∀ x, 0 ≤ P x) (h : ∑ x, P x = 1)
    (A : U → I → ℝ) (B : V → I → ℝ) (lam : ℝ)
    (q : U → V → ℝ) (hq : ∀ u v, q u v = ∑ i, A u i * B v i) :
    trace P A B lam = lam ^ 2 * rep P (delta q) / 2 := by
  unfold trace
  simp_rw [mixed_eq hp h, cov_rep h]
  simp only [rep, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [delta, overlap, hq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## Product prior and the two signs -/

noncomputable def base (p : U → ℝ) (w : V → ℝ) (x : U × V) : ℝ := p x.1 * w x.2

omit [Fintype U] [Fintype V] in
theorem base_nonneg {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hw : ∀ v, 0 ≤ w v) :
    ∀ x, 0 ≤ base p w x := fun _ => mul_nonneg (hp _) (hw _)

theorem base_total {p : U → ℝ} {w : V → ℝ}
    (hp₁ : ∑ u, p u = 1) (hw₁ : ∑ v, w v = 1) :
    ∑ x, base p w x = 1 := by
  simp only [Fintype.sum_prod_type, base, ← Finset.mul_sum, hw₁, mul_one, hp₁]

noncomputable def thermal (p : U → ℝ) (w : V → ℝ) (q : U → V → ℝ) (a : ℝ) :=
  law (base p w) (fun x => -overlap q x) a

theorem thermal_total {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (q : U → V → ℝ) (a : ℝ) :
    ∑ x, thermal p w q a x = 1 :=
  law_total (base_nonneg hp hw) (by rw [base_total hp₁ hw₁]; exact one_ne_zero) _ _

theorem thermal_nonneg {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hw : ∀ v, 0 ≤ w v)
    (q : U → V → ℝ) (a : ℝ) : ∀ x, 0 ≤ thermal p w q a x := by
  intro x
  exact div_nonneg (mul_nonneg (base_nonneg hp hw x) (exp_pos _).le)
    (Finset.sum_nonneg fun y _ => mul_nonneg (base_nonneg hp hw y) (exp_pos _).le)

theorem thermal_rep (p : U → ℝ) (w : V → ℝ) (q : U → V → ℝ) (a : ℝ) (H : ℝ → ℝ) :
    rep (thermal p w q a) (weight q H) = pairMean p w q a H := by
  simp only [rep, thermal, law, norm, ray, Fintype.sum_prod_type, base, weight,
    delta, overlap, pairMean, mul_neg, neg_mul, mul_assoc]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]

/-- The mixed trace in `eq:differentiate` equals the signed
two-replica term and is nonpositive at every fixed background field. -/
theorem thermal_trace {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (A : U → I → ℝ) (B : V → I → ℝ) (lam : ℝ)
    (q : U → V → ℝ) (hq : ∀ u v, q u v = ∑ i, A u i * B v i)
    {a : ℝ} (ha : 0 ≤ a) :
    trace (thermal p w q a) A B lam = lam ^ 2 * pairMean p w q a (fun _ => 1) / 2 ∧
      trace (thermal p w q a) A B lam ≤ 0 := by
  have he := trace_eq (thermal_nonneg hp hw q a) (thermal_total hp hp₁ hw hw₁ q a)
    A B lam q hq
  have hd : weight q (fun _ => 1) = delta q := by
    funext x y
    simp only [weight, one_mul]
  rw [← hd, thermal_rep] at he
  refine ⟨he, ?_⟩
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (first_sign hp hw q ha)) (by norm_num)

noncomputable def free (p : U → ℝ) (w : V → ℝ) (q : U → V → ℝ) (a : ℝ) : ℝ :=
  log (∑ u, ∑ v, p u * w v * exp (-a * q u v))

theorem free_eq (p : U → ℝ) (w : V → ℝ) (q : U → V → ℝ) :
    free p w q = fun s => log (norm (base p w) (fun x => -overlap q x) s) := by
  funext s
  simp only [free, norm, Fintype.sum_prod_type, ray, base, overlap, mul_neg, neg_mul]

/-- The second derivative in `eq:differentiate` for the finite
log partition as the interaction parameter varies. -/
theorem thermal_second {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (q : U → V → ℝ) (a : ℝ) :
    deriv (deriv (free p w q)) a = cov (thermal p w q a) (overlap q) (overlap q) := by
  have hf := free_eq p w q
  have hn : ∑ x, base p w x ≠ 0 := by rw [base_total hp₁ hw₁]; exact one_ne_zero
  rw [hf, log_second (base_nonneg hp hw) hn]
  simp only [cov, thermal, mean, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]

/-- `eq:weighted` after Gaussian integration by parts, including the bound
from the second exchange sign in `eq:signs`. -/
theorem thermal_weighted {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (q : U → V → ℝ) (hq : ∀ u v, q u v ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    let J := -rep (thermal p w q a) (fun x y => (1 - overlap q x) * score q x y)
    J = deriv (deriv (free p w q)) a - pairMean p w q a (fun t => 2 - t) / 2 ∧
      deriv (deriv (free p w q)) a ≤ J := by
  intro J
  have he := weighted_score (thermal_total hp hp₁ hw hw₁ q a) q
  rw [← thermal_second hp hp₁ hw hw₁ q a, thermal_rep] at he
  refine ⟨he, ?_⟩
  dsimp only [J]
  rw [he]
  linarith [second_sign hp hw q hq ha]

/-! ## Thermal derivatives appearing after Gaussian integration by parts -/

private theorem cov_one {P : S → ℝ} (h : ∑ x, P x = 1) (f g : S → ℝ) :
    cov P f g = rep P (fun x y => f x * (g x - g y)) := by
  unfold cov
  rw [← rep_left h (fun x => f x * g x), ← rep_mul]
  simp only [rep, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem response_eq {P : S → ℝ} (hp : ∀ x, 0 ≤ P x) (h : ∑ x, P x = 1)
    (f g : S → ℝ) :
    deriv (fun t => mean (law P g t) f) 0 = rep P (fun x y => f x * (g x - g y)) := by
  have hn : ∑ i, P i ≠ 0 := by rw [h]; exact one_ne_zero
  have he := law_zero h g
  rw [(mean_diff hp hn f g 0).deriv, he, cov_one h]

/-- At a fixed background law, the first response shifts the first field
while observing the second coordinate. The other response reverses roles. -/
noncomputable def response (P : U × V → ℝ) (A : U → I → ℝ) (B : V → I → ℝ)
    (lam : ℝ) (phi : U × V → ℝ) : ℝ :=
  ∑ i, (deriv (fun t => mean (law P (fun x => lam * A x.1 i) t)
            (fun x => phi x * B x.2 i)) 0 +
         deriv (fun t => mean (law P (fun x => lam * B x.2 i) t)
            (fun x => phi x * A x.1 i)) 0)

theorem response_score {P : U × V → ℝ} (hp : ∀ x, 0 ≤ P x) (h : ∑ x, P x = 1)
    (A : U → I → ℝ) (B : V → I → ℝ) (lam : ℝ)
    (q : U → V → ℝ) (hq : ∀ u v, q u v = ∑ i, A u i * B v i)
    (phi : U × V → ℝ) :
    response P A B lam phi = lam * rep P (fun x y => phi x * score q x y) := by
  unfold response
  simp_rw [response_eq hp h]
  simp only [rep, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [score, overlap, hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The thermal divergence in `eq:ibp`, prior to the factor `-(1-r²)`. -/
theorem response_plain {P : U × V → ℝ} (hp : ∀ x, 0 ≤ P x) (h : ∑ x, P x = 1)
    (A : U → I → ℝ) (B : V → I → ℝ) (lam : ℝ)
    (q : U → V → ℝ) (hq : ∀ u v, q u v = ∑ i, A u i * B v i) :
    response P A B lam (fun _ => 1) = lam * rep P (delta q) := by
  rw [response_score hp h A B lam q hq]
  simp only [one_mul, score_rep]

/-- The weighted thermal divergence in `eq:weighted`, with its minus sign. -/
theorem response_weighted {P : U × V → ℝ} (hp : ∀ x, 0 ≤ P x) (h : ∑ x, P x = 1)
    (A : U → I → ℝ) (B : V → I → ℝ) (lam : ℝ)
    (q : U → V → ℝ) (hq : ∀ u v, q u v = ∑ i, A u i * B v i) :
    -response P A B lam (fun x => 1 - overlap q x) =
      lam * (cov P (overlap q) (overlap q) - rep P (weight q (fun t => 2 - t)) / 2) := by
  rw [response_score hp h A B lam q hq, ← weighted_score h, mul_neg]

/-- The fixed-field bound used both in the integration and for large tilt. -/
theorem free_bound {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (q : U → V → ℝ) (hq : ∀ u v, |q u v| ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    |free p w q a| ≤ a := by
  let W := fun u v => p u * w v * exp (-a * q u v)
  have hs (b : ℝ) : ∑ u, ∑ v, p u * w v * b = b := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hw₁, mul_one, hp₁, one_mul]
  have hl : exp (-a) ≤ ∑ u, ∑ v, W u v := by
    rw [← hs (exp (-a))]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg (hp u) (hw v))
    simpa using mul_le_mul_of_nonpos_left (abs_le.mp (hq u v)).2 (neg_nonpos.mpr ha)
  have hu : ∑ u, ∑ v, W u v ≤ exp a := by
    rw [← hs (exp a)]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg (hp u) (hw v))
    simpa using mul_le_mul_of_nonpos_left (abs_le.mp (hq u v)).1 (neg_nonpos.mpr ha)
  have h1 := log_le_log (exp_pos _) hl
  have h2 := log_le_log (lt_of_lt_of_le (exp_pos _) hl) hu
  rw [log_exp] at h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

/-- Large-tilt case of `eq:log` pointwise, using the sharper constant 2. -/
theorem large_tilt {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (q : U → V → ℝ) (hq : ∀ u v, |q u v| ≤ 1)
    {a lam : ℝ} (hl : 0 < lam) (ha : lam / 2 ≤ a) :
    free p w q a ≤ 2 * a ^ 2 / lam := by
  have h : 0 ≤ a := by linarith
  refine le_trans (abs_le.mp (free_bound hp hp₁ hw hw₁ q hq h)).2 ?_
  rw [le_div_iff₀ hl]
  nlinarith [mul_le_mul_of_nonneg_right ha h]

/-- The slope at zero is the negative dot product of the two means.
Its sign need not be fixed when the two marginals differ. -/
theorem slope_zero {p : U → ℝ} {w : V → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (hw : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1)
    (A : U → I → ℝ) (B : V → I → ℝ)
    (q : U → V → ℝ) (hq : ∀ u v, q u v = ∑ i, A u i * B v i) :
    deriv (free p w q) 0 =
      -∑ i, mean p (fun u => A u i) * mean w (fun v => B v i) := by
  have hf := free_eq p w q
  have hn : ∑ x, base p w x ≠ 0 := by rw [base_total hp₁ hw₁]; exact one_ne_zero
  have he := law_zero (base_total hp₁ hw₁) (fun x => -overlap q x)
  rw [hf, (log_diff (base_nonneg hp hw) hn _ 0).deriv, he]
  simp only [mean, overlap, hq, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, ← Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by unfold base; ring

/-- In particular the slope is nonpositive for the same marginal. -/
theorem slope_same {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (hp₁ : ∑ u, p u = 1)
    (A : U → I → ℝ) (q : U → U → ℝ)
    (hq : ∀ u v, q u v = ∑ i, A u i * A v i) :
    deriv (free p p q) 0 ≤ 0 := by
  rw [slope_zero hp hp₁ hp hp₁ A A q hq]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

end Covariance
