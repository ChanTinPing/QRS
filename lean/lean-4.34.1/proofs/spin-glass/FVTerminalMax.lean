module

public import FVTerminalEdge
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.InfinitePi
@[expose] public section

/-!
# The entropy estimate on the restricted spin configurations
-/

namespace FVTerminal
open MeasureTheory ProbabilityTheory Real SpinChain
open scoped NNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {n L : ℕ}

private theorem entry (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : |b| ≤ 1) (t : ℝ) :
    (∫ u, exp (t * (score ν u * b)) ∂ν) ≤ exp (t^2 / 2) := by
  have hm : (∫ u, score ν u * b ∂ν) = 0 := by rw [integral_mul_const, score_mean, zero_mul]
  have hs : ∀ᵐ u ∂ν, score ν u * b ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ae_of_all _ fun u => abs_le.mp ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (score_le ν u)).trans hb
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((measurable_score ν).mul_const b).aemeasurable hs hm
  have he : (((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 := by
    push_cast
    norm_num
  simpa only [mgf, he, one_mul] using h.mgf_le t

def embed (j : Fin n → Fin L) (e : Edge n) : Edge L := (j e.1, j e.2)

private theorem selected (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {j : Fin n → Fin L} (hj : Function.Injective j) :
    MeasurePreserving (fun g : Draw L => fun e => g (embed j e))
      (iid ν (Edge L)) (iid ν (Edge n)) := by
  have he : Function.Injective (embed j) := by
    intro x y h
    exact Prod.ext (hj (congrArg Prod.fst h)) (hj (congrArg Prod.snd h))
  refine ⟨by fun_prop, ?_⟩
  unfold iid
  rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Edge L => ν) he

def coeff (x : Spin n) (e : Edge n) := if e.1 < e.2 then bond x e else 0

private theorem coeff_le (x : Spin n) (e : Edge n) : |coeff x e| ≤ 1 := by
  unfold coeff
  split
  · exact (bond_abs _ _).le
  · norm_num

def Z (ν : Measure ℝ) (j : Fin n → Fin L) (g : Draw L) (x : Spin n) : ℝ :=
  ∑ e : Edge n, score ν (g (embed j e)) * coeff x e

private theorem measurable_Z (ν : Measure ℝ) (j : Fin n → Fin L) (x : Spin n) :
    Measurable (fun g => Z ν j g x) :=
  Finset.measurable_fun_sum _ (fun e _ =>
    ((measurable_score ν).comp (measurable_pi_apply (embed j e))).mul_const (coeff x e))

private theorem Z_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : Fin n → Fin L)
    (g : Draw L) (x : Spin n) : |Z ν j g x| ≤ (n : ℝ)^2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (e : Edge n) : |score ν (g (embed j e)) * coeff x e| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (score_le ν _)).trans (coeff_le x e)
  refine (Finset.sum_le_sum (fun e _ => he e)).trans ?_
  simp [Edge, sq]

private theorem exp_int (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : Fin n → Fin L)
    (x : Spin n) (t : ℝ) :
    Integrable (fun g => exp (t * Z ν j g x)) (iid ν (Edge L)) := by
  refine int_bound ((measurable_const.mul (measurable_Z ν j x)).exp)
    (exp (|t| * (n:ℝ)^2)) fun g => ?_
  rw [abs_of_pos (exp_pos _), exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Z_le _ _ _ _) (abs_nonneg _)

private theorem exp_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {j : Fin n → Fin L} (hj : Function.Injective j) (x : Spin n) (t : ℝ) :
    (∫ g, exp (t * Z ν j g x) ∂iid ν (Edge L)) ≤ exp ((n:ℝ)^2 * (t^2 / 2)) := by
  let F := fun g : Draw n => exp (t * ∑ e, score ν (g e) * coeff x e)
  have hm : Measurable F := by
    apply Measurable.exp
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun e _ =>
      ((measurable_score ν).comp (measurable_pi_apply e)).mul_const _)
  have he := integral_map (selected ν hj).measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := (iid ν (Edge L)).map fun g e => g (embed j e)))
  rw [(selected ν hj).map_eq] at he
  refine he.symm.le.trans ?_
  unfold F iid
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun e u => exp (t * (score ν u * coeff x e)))]
  refine (Finset.prod_le_prod₀ (fun e _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun e _ => entry ν _ (coeff_le x e) t)).trans ?_
  rw [← Real.exp_sum]
  simp [Edge, sq]

private def budget (ν : Measure ℝ) (j : Fin n → Fin L) (t : ℝ) (g : Draw L) :=
  exp (-2*n) * ∑ x : Spin n, exp (t * Z ν j g x)

private theorem budget_int (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : Fin n → Fin L)
    (t : ℝ) : Integrable (budget ν j t) (iid ν (Edge L)) :=
  (integrable_finsetSum _ (fun x _ => exp_int ν j x t)).const_mul _

private theorem pay (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {j : Fin n → Fin L} (hj : Function.Injective j) (hn : 0 < n) :
    (∫ g, budget ν j (√(n:ℝ))⁻¹ g ∂iid ν (Edge L)) ≤ 1 := by
  have h : 0 < (n:ℝ) := by positivity
  have hx (x : Spin n) : (∫ g, exp ((√(n:ℝ))⁻¹ * Z ν j g x) ∂iid ν (Edge L)) ≤ exp n := by
    refine (exp_bound ν hj _ _).trans (exp_le_exp.mpr ?_)
    rw [inv_pow, sq_sqrt h.le]
    field_simp
    linarith
  unfold budget
  rw [integral_const_mul, integral_finsetSum _ fun x _ => exp_int ν j x _]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hx x)
    (exp_pos _).le) ?_
  have hc : (Fintype.card (Spin n) : ℝ) ≤ exp n := by
    rw [show Fintype.card (Spin n) = 2^n by simp [Spin]]
    push_cast
    rw [← mul_one (n:ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
    (exp_pos _).le) ?_
  rw [← exp_add, ← exp_add, show -2*(n:ℝ) + (n+n) = 0 by ring, exp_zero]

private theorem reward (ν : Measure ℝ) (j : Fin n → Fin L) (t : ℝ)
    (g : Draw L) (x : Spin n) : t * Z ν j g x ≤ 2 * n + budget ν j t g := by
  have h := add_one_le_exp (-2 * (n:ℝ) + t * Z ν j g x)
  rw [exp_add] at h
  have hu : exp (-2 * (n:ℝ)) * exp (t * Z ν j g x) ≤ budget ν j t g :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun y => exp (t * Z ν j g y))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ x)) (exp_pos _).le
  linarith

private theorem subbond (s : Spin L) (j : Fin n → Fin L) (e : Edge n) :
    bond (s ∘ j) e = bond s (embed j e) := by
  have h {k : ℕ} (x : Spin k) (i : Fin k) : SpinChain.sign x i =
      if x i then 1 else -1 := by rw [SpinChain.sign, dite_eq_left i.isLt]
  rw [bond, bond, h, h, h, h]
  rfl

variable {p : Spin L → ℝ} {per : Bool} {β σ : ℝ}

def upper (n : ℕ) : Finset (Edge n) := Finset.univ.filter (fun e => e.1 < e.2)

private theorem gain_sum (ν : Measure ℝ) (j : Fin n → Fin L) (g : Draw L) :
    ∑ e ∈ upper n, gain ν per β σ p (embed j e) g =
      ∑ x, gibbs per β σ p g x * Z ν j g (x ∘ j) := by
  simp only [Z, coeff, mul_ite, mul_zero, ← Finset.sum_filter, subbond]
  simp only [gain, corr, Covariance.mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold upper
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  ring

theorem max_gain (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {j : Fin n → Fin L} (hj : Function.Injective j) (hn : 0 < n)
    (hp : ∀ x, 0 ≤ p x) (hp' : ∑ x, p x ≠ 0) :
    (∑ e ∈ upper n, ∫ g, gain ν per β σ p (embed j e) g ∂iid ν (Edge L)) ≤
      3 * (n:ℝ) * √(n:ℝ) := by
  let t := (√(n:ℝ))⁻¹
  let S := fun g => ∑ e ∈ upper n, gain ν per β σ p (embed j e) g
  have hi : Integrable S (iid ν (Edge L)) :=
    integrable_finsetSum _ fun _ _ => gain_int hp hp' _
  have hb (g : Draw L) : t * S g ≤ 2 * n + budget ν j t g := by
    unfold S
    rw [gain_sum, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun x =>
      gibbs per β σ p g x * (2 * n + budget ν j t g)) fun x _ => ?_) ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (reward _ _ _ _ _) (gibbs_nonneg hp _ _)
    · rw [← Finset.sum_mul, gibbs_total hp hp', one_mul]
  have hu := integral_mono (hi.const_mul t) ((integrable_const _).add (budget_int ν j t)) hb
  simp only [Pi.add_apply] at hu
  rw [integral_const_mul, integral_add (integrable_const _) (budget_int ν j t), integral_const,
    probReal_univ, one_smul] at hu
  have hh : t * (∫ g, S g ∂iid ν (Edge L)) ≤ 3 * n :=
    hu.trans (by have h := pay ν hj hn; unfold t; have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
                 linarith)
  rw [← integral_finsetSum _ (fun e _ => gain_int hp hp' _)]
  rw [mul_comm (3 * (n:ℝ))]
  exact (inv_mul_le_iff₀ (by positivity : 0 < √(n:ℝ))).mp hh

end
end FVTerminal
