module

public import SpinChain
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-!
# Order in independent Gaussian boundary fields

The first random vector carries internal edge disorder, and the second
is a standard Gaussian per site. Each exterior field has marginal
variance c(i)^2. Both signs of the boundary use the same two vectors.
-/

namespace ChainBoundary
open MeasureTheory Real FiniteField GaussianFloor SpinChain
noncomputable section

abbrev Draw (L : ℕ) := (Edge L → ℝ) × (Fin L → ℝ)

def disorder (L : ℕ) := (std (Edge L)).prod (std (Fin L))

instance prob (L : ℕ) : IsProbabilityMeasure (disorder L) := by
  unfold disorder
  infer_instance

variable {L : ℕ} {β σ : ℝ} {c : Fin L → ℝ}

def vec (x : Spin L) (i : Fin L) : ℝ := sign x i

def charge (c h : Fin L → ℝ) (x : Spin L) : ℝ :=
  ∑ i, c i * h i * vec x i

def law (β σ : ℝ) (c : Fin L → ℝ) (d : Draw L) : Spin L → ℝ :=
  Covariance.law (fun x => exp (β * charge c d.2 x)) (energy false σ d.1) β

def mag (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) (d : Draw L) : ℝ :=
  Covariance.mean (law β σ c d) (fun x => vec x i)

def square (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) : ℝ :=
  ∫ d, mag β σ c i d ^ 2 ∂disorder L

def gap (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) : ℝ :=
  ∫ d, (mag β σ c i d - mag β σ (-c) i d)^2 ∂disorder L

def test (β σ : ℝ) (c : Fin L → ℝ) (f : Spin L × Spin L → ℝ) (d : Draw L) :=
  pair (law β σ c d) f

private theorem sum_exp (f : Spin L → ℝ) : ∑ x, exp (f x) ≠ 0 :=
  (Finset.sum_pos (fun i _ => exp_pos (f i)) Finset.univ_nonempty).ne'

theorem law_total (β σ : ℝ) (c : Fin L → ℝ) (d : Draw L) :
    ∑ x, law β σ c d x = 1 :=
  Covariance.law_total (fun _ => (exp_pos _).le) (sum_exp _) _ _

theorem law_nonneg (β σ : ℝ) (c : Fin L → ℝ) (d : Draw L) (x : Spin L) :
    0 ≤ law β σ c d x := by
  unfold law Covariance.law Covariance.norm Covariance.ray
  positivity

private theorem measurable_law (β σ : ℝ) (c : Fin L → ℝ) (x : Spin L) :
    Measurable (fun d => law β σ c d x) := by
  unfold law Covariance.law Covariance.norm Covariance.ray charge energy
  fun_prop

theorem integral_test (β σ : ℝ) (c : Fin L → ℝ) (f : Spin L × Spin L → ℝ) :
    Integrable (test β σ c f) (disorder L) := by
  have hm := measurable_law β σ c
  refine .of_bound ?_ (∑ z, |f z|) (ae_of_all _ fun d => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold test pair Covariance.mean Covariance.base
    fun_prop
  · have h := Covariance.base_nonneg (law_nonneg β σ c d) (law_nonneg β σ c d)
    have ht := Covariance.base_total (law_total β σ c d) (law_total β σ c d)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun z _ => by
      rw [abs_mul, abs_of_nonneg (h z)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum
        (fun w _ => h w) (Finset.mem_univ z)).trans_eq ht)

/-- Same conditional Gibbs weights, now with the internal disorder
absorbed in the prior. -/
theorem law_field (β σ : ℝ) (c : Fin L → ℝ) (d : Draw L) :
    law β σ c d = tilt (fun x => exp (β * energy false σ d.1 x)) vec 1
      (diag (fun i => β * c i) d.2) := by
  have he : Covariance.ray (fun x => exp (β * charge c d.2 x)) (energy false σ d.1) β =
      Covariance.ray (fun x => exp (β * energy false σ d.1 x))
        (fun x => ∑ i, diag (fun i => β * c i) d.2 i * vec x i) 1 := by
    funext x
    rw [Covariance.ray, Covariance.ray, one_mul, mul_comm]
    congr 2
    rw [charge, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [diag_apply]; ring
  unfold law tilt Covariance.law Covariance.norm
  rw [he]

theorem magnetization_bound (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) (d : Draw L) :
    |mag β σ c i d| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (law_nonneg β σ c d _), vec, abs_sign, mul_one, law_total]
  exact le_rfl

theorem square_integrable (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) :
    Integrable (fun d => mag β σ c i d ^ 2) (disorder L) := by
  have hm := measurable_law β σ c
  refine .of_bound ?_ 1 (ae_of_all _ fun d => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold mag Covariance.mean
    fun_prop
  · rw [Real.norm_eq_abs, abs_pow]
    simpa only [one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (magnetization_bound β σ c i d) 2

theorem square_le (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) : square β σ c i ≤ 1 := by
  refine le_trans (integral_mono (square_integrable β σ c i) (integrable_const (1 : ℝ)) ?_)
    (by simp)
  intro d
  simpa only [sq_abs, one_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (magnetization_bound β σ c i d) 2

def flip (L : ℕ) : Equiv.Perm (Spin L) :=
  ⟨fun x i => !(x i), fun x i => !(x i),
    fun x => funext fun i => Bool.not_not (x i), fun x => funext fun i => Bool.not_not (x i)⟩

theorem flip_sign (x : Spin L) (i : Fin L) : sign (flip L x) i = -sign x i := by
  simp only [sign, dite_eq_left i.isLt]
  change (if !(x i) then (1 : ℝ) else -1) = - (if x i then 1 else -1)
  cases x i <;> simp

theorem flip_law (β σ : ℝ) (c : Fin L → ℝ) (d : Draw L) (x : Spin L) :
    law β σ c d (flip L x) = law β σ (-c) d x := by
  have he (y : Spin L) : energy false σ d.1 (flip L y) = energy false σ d.1 y := by
    unfold energy
    simp only [flip_sign, mul_neg, neg_mul, neg_neg]
  have hf (y : Spin L) : charge c d.2 (flip L y) = charge (-c) d.2 y := by
    unfold charge vec
    simp only [flip_sign, Pi.neg_apply, neg_mul, mul_neg]
  have hr (y : Spin L) :
      Covariance.ray (fun z => exp (β * charge c d.2 z)) (energy false σ d.1) β (flip L y) =
      Covariance.ray (fun z => exp (β * charge (-c) d.2 z)) (energy false σ d.1) β y := by
    rw [Covariance.ray, Covariance.ray, he, hf]
  unfold law Covariance.law Covariance.norm
  rw [hr, ← Equiv.sum_comp (flip L)
    (Covariance.ray (fun z => exp (β * charge c d.2 z)) (energy false σ d.1) β)]
  simp only [hr]

theorem flip_mag (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) (d : Draw L) :
    mag β σ (-c) i d = -mag β σ c i d := by
  unfold mag Covariance.mean vec
  rw [← Equiv.sum_comp (flip L) (fun x => law β σ c d x * sign x i)]
  simp only [flip_law, flip_sign, mul_neg, Finset.sum_neg_distrib, neg_neg]

theorem gap_eq (β σ : ℝ) (c : Fin L → ℝ) (i : Fin L) :
    gap β σ c i = 4 * square β σ c i := by
  have hh (d : Draw L) : (mag β σ c i d - mag β σ (-c) i d)^2 = 4 * mag β σ c i d ^ 2 := by
    rw [flip_mag]
    ring
  simp only [gap, square, hh, integral_const_mul]

theorem overlap_fin (z : Spin L × Spin L) :
    overlap z = (∑ i : Fin L, site z i) / (L : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (site z)]
  simp [overlap, ChainOrder.meanOn, Nat.Ico_zero_eq_range]

theorem magnetic_identity (β σ : ℝ) (c : Fin L → ℝ) :
    (∫ d, test β σ c overlap d ∂disorder L) =
      (∑ i, square β σ c i) / (L : ℝ) := by
  have hsite (d : Draw L) (i : Fin L) :
      (∑ z : Spin L × Spin L,
        Covariance.base (law β σ c d) (law β σ c d) z * site z i) = mag β σ c i d ^ 2 := by
    rw [Fintype.sum_prod_type, sq]
    exact Covariance.rep_mul _ (fun x => vec x i) (fun x => vec x i)
  have h (d : Draw L) :
      test β σ c overlap d = (∑ i, mag β σ c i d ^ 2) / (L : ℝ) := by
    unfold test pair Covariance.mean
    simp only [overlap_fin, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hsite]
  simp only [h]
  rw [integral_div, integral_finsetSum _ (fun i _ => square_integrable β σ c i)]
  rfl

def unitSpin (x : Spin L) (i : Fin L) := vec x i / √(L : ℝ)

theorem unit_q (x y : Spin L) : q unitSpin x y = overlap (x,y) := by
  rw [overlap_fin, q, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unitSpin, unitSpin, div_mul_div_comm, ← sq, sq_sqrt (by positivity)]
  exact congrArg (fun t => t / (L : ℝ)) (mul_comm (vec y i) (vec x i))

theorem unit_norm (hn : 0 < L) (x : Spin L) : ∑ i, unitSpin x i ^ 2 ≤ 1 := by
  have hh (i : Fin L) : vec x i ^ 2 = 1 := by
    rw [vec, ← sq_abs, abs_sign, one_pow]
  simp only [unitSpin, div_pow, hh, sq_sqrt (by positivity : (0 : ℝ) ≤ L)]
  simp [hn.ne']

def qneg (w : Spin L × Spin L) := max (-overlap w) 0

/-- The variance guaranteed by the first L exterior sites on the right. -/
def floorSD (σ : ℝ) (L : ℕ) : ℝ := √(L : ℝ) * (2 * (L : ℝ))^(-σ)

def fieldSize (β σ : ℝ) (L : ℕ) : ℝ := β * floorSD σ L * √(L : ℝ)

theorem size_le (hb : 0 < β) (hu : σ < 1) (hn : 0 < L) :
    β * (2 : ℝ)^(-σ) ≤ fieldSize β σ L := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hn
  have h : (1 : ℝ) ≤ (L : ℝ)^(1-σ) := one_le_rpow hl (by linarith)
  calc
    _ ≤ β * (2 : ℝ)^(-σ) * (L : ℝ)^(1-σ) := le_mul_of_one_le_right (by positivity) h
    _ = _ := by
      rw [fieldSize, floorSD, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (by positivity : (0 : ℝ) ≤ L), sub_eq_add_neg,
        rpow_add (by positivity : (0 : ℝ) < L), rpow_one]
      linear_combination -β * (2 : ℝ)^(-σ) * (L : ℝ)^(-σ) *
        (sq_sqrt (by positivity : (0 : ℝ) ≤ L))

/-- Average first over the independent exterior fields. -/
theorem neg_bound (H : Positive) (hb : 0 < β) (hn : 0 < L)
    (hc : ∀ i, floorSD σ L ^ 2 ≤ c i ^ 2) :
    (∫ d, test β σ c qneg d ∂disorder L) ≤ Scales.D (fieldSize β σ L) := by
  have hi := integral_test β σ c qneg
  unfold disorder at hi ⊢
  rw [integral_prod _ hi]
  refine le_trans (integral_mono hi.integral_prod_left
    (integrable_const (Scales.D (fieldSize β σ L))) ?_) (by simp)
  intro g
  let p := fun x => exp (β * energy false σ g x)
  have he : qneg (L := L) = negQ unitSpin := by
    funext w
    rw [qneg, negQ, unit_q]
  have heq : (fun h => test β σ c qneg (g,h)) =
      fun h => pair (tilt p vec 1 (diag (fun i => β * c i) h)) (negQ unitSpin) := by
    funext h
    rw [test, law_field, he]
  dsimp only
  rw [heq]
  change annealed p vec (fun i => β * c i) (negQ unitSpin) ≤ _
  refine GaussianFloor.extract (b := fun _ => β * floorSD σ L) H
    (fun _ => (exp_pos _).le) (sum_exp _) ?_ ?_ (unit_norm hn) ?_
  · intro i
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (hc i) (sq_nonneg _)
  · intro x i
    have ht : 0 < √(L : ℝ) := by positivity
    rw [fieldSize, unitSpin]
    field_simp
  · unfold fieldSize floorSD
    positivity

/-- Average first over the internal disorder, with the exterior field
held fixed as a nonrandom prior. -/
theorem abs_bound (H : Positive) (hσ : 0 ≤ σ) (hu : σ < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L : ℕ), 0 < L → ∀ (c : Fin L → ℝ),
      7/8 ≤ ∫ d, test β σ c (fun w => |overlap w|) d ∂disorder L := by
  obtain ⟨β₀, ht⟩ := SpinChain.uniform_order H hσ hu (by norm_num : (0 : ℝ) < 1/8)
  refine ⟨β₀, ?_⟩
  intro β hb L hn c
  have hi := integral_test β σ c (fun w => |overlap w|)
  unfold disorder at hi ⊢
  rw [integral_prod_symm _ hi]
  refine le_trans ?_ (integral_mono (integrable_const (7/8 : ℝ)) hi.integral_prod_right ?_)
  · simp
  intro h
  let p := fun x => exp (β * charge c h x)
  have hp := (ht β hb L hn false p (fun _ => (exp_pos _).le) (sum_exp _)).1
  rw [expect_energy] at hp
  exact (show (7 : ℝ)/8 ≤ 1 - 1/8 by norm_num).trans hp.le

private theorem signed_test (β σ : ℝ) (c : Fin L → ℝ) (d : Draw L) :
    test β σ c overlap d = test β σ c (fun w => |overlap w|) d - 2 * test β σ c qneg d := by
  have hid (z : Spin L × Spin L) : overlap z = |overlap z| - 2 * qneg z := by
    rcases le_total 0 (overlap z) with h | h
    · rw [qneg, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
      ring
    · rw [qneg, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
      ring
  unfold test pair Covariance.mean
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact (congrArg (fun t => Covariance.base (law β σ c d) (law β σ c d) z * t) (hid z)).trans
    (by ring)

/-- The 3/4 consequence of `eq:mags`, with a single inverse-temperature threshold for every
volume and every collection of exterior amplitudes above the floor. -/
theorem average (H : Positive) (hσ : 0 ≤ σ) (hu : σ < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L : ℕ), 0 < L → ∀ (c : Fin L → ℝ),
      (∀ i, floorSD σ L ^ 2 ≤ c i ^ 2) →
      (3 : ℝ)/4 ≤ (∑ i, square β σ c i) / (L : ℝ) := by
  obtain ⟨b, h⟩ := abs_bound H hσ hu
  refine ⟨max b (exp 160000 / (2 : ℝ)^(-σ)), ?_⟩
  intro β hβ L hn c hc
  have hle := (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^(-σ))).mp
    ((le_max_right _ _).trans hβ)
  have hb : 0 < β := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hβ)
  have ht := h β ((le_max_left _ _).trans hβ) L hn c
  have hn' := neg_bound H hb hn hc
  have hfield : 160000 ≤ log (fieldSize β σ L) := by
    have hl := log_le_log (exp_pos _) (hle.trans (size_le hb hu hn))
    rwa [log_exp] at hl
  have hd : Scales.D (fieldSize β σ L) ≤ 1/16 := by
    refine (Scales.D_tail (by linarith : 32 ≤ log (fieldSize β σ L))).trans ?_
    have hs := Real.le_sqrt_of_sq_le (show (400 : ℝ)^2 ≤ log (fieldSize β σ L) by linarith)
    exact (div_le_iff₀ (by linarith : 0 < √(log (fieldSize β σ L)))).mpr (by linarith)
  rw [← magnetic_identity]
  simp only [signed_test]
  rw [integral_sub (integral_test β σ c _) ((integral_test β σ c qneg).const_mul 2),
    integral_const_mul]
  linarith

/-- Middle-half selection in a length divisible by four. The selected
site depends only on the law. -/
theorem middle {k : ℕ} (hk : 0 < k) (hlen : L = 4*k)
    (hav : (3 : ℝ)/4 ≤ (∑ i, square β σ c i) / (L : ℝ)) :
    ∃ i : Fin L, L ≤ 4*i.val ∧ 4*i.val < 3*L ∧ 1/2 ≤ square β σ c i ∧ 2 ≤ gap β σ c i := by
  let a : Fin L := ⟨k, by omega⟩
  let b : Fin L := ⟨3*k, by omega⟩
  have hm : (Finset.Ico a b).Nonempty :=
    ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, show k < 3*k by omega⟩⟩
  have hcard : (Fintype.card (Fin L) : ℝ) ≤ 2 * ((Finset.Ico a b).card : ℝ) := by
    rw [Fintype.card_fin, Fin.card_Ico]
    exact_mod_cast (show L ≤ 2*(3*k-k) by omega)
  have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hav' := (le_div_iff₀ hl).mp hav
  obtain ⟨i, hi, hsq⟩ := BlockLoss.middle_site (square β σ c) _ hm
    (square_le β σ c) hcard (by rw [Fintype.card_fin]; linarith)
  have ht := Finset.mem_Ico.mp hi
  change k ≤ i.val ∧ i.val < 3*k at ht
  exact ⟨i, by omega, by omega, hsq, by rw [gap_eq]; linarith⟩

end

end ChainBoundary
