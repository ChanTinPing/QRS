module

public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section

/-! The truncated Poisson sum in the high-side sparse pair calculation.
The quadratic exponent vanishes at the mean, so only its variation on
the retained range enters the upper bound. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def poissonMass (S : ℝ) (j : ℕ) : ℝ := exp (-S) * S^j / j.factorial

def poissonMGF (S t : ℝ) : ℝ := exp (S*(exp t-1-t))

theorem poissonMGF_hasSum (S t : ℝ) :
    HasSum (fun j => poissonMass S j * exp (t*((j:ℝ)-S))) (poissonMGF S t) := by
  have series := (NormedSpace.expSeries_div_hasSum_exp (S*exp t)).mul_left (exp (-S-t*S))
  convert series using 1
  · funext j
    rw [poissonMass, mul_pow, ← exp_natCast_mul]
    calc
      _ = S^j / j.factorial * exp (-S+t*((j:ℝ)-S)) := by rw [exp_add]; ring
      _ = _ := by rw [show -S+t*((j:ℝ)-S) = (-S-t*S)+(j:ℝ)*t by ring, exp_add]; ring
  · rw [← exp_eq_exp_ℝ, ← exp_add, poissonMGF]
    congr 1
    ring

private theorem poisson_hasSum (S : ℝ) : HasSum (poissonMass S) 1 := by
  simpa [poissonMGF] using poissonMGF_hasSum S 0

private theorem abs_exp_le (u : ℝ) {r : ℝ} (hr : 0 < r) :
    exp |u| ≤ exp u + exp (-u) - 1 + r*(exp (u/r) + exp (-u/r)) := by
  have h (x : ℝ) (hx : 0 ≤ x) : x ≤ r*(exp (x/r) + exp (-x/r)) := by
    calc
      x = r*(x/r) := by field_simp [hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (x/r),exp_pos (-x/r)]) hr.le
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    linarith [h u hu,add_one_le_exp (-u)]
  · have hn : 0 ≤ -u := by linarith
    rw [abs_of_nonpos (by linarith)]
    have hh := h (-u) hn
    rw [neg_div,neg_neg,add_comm] at hh
    simpa only [neg_div] using (show exp (-u) ≤ exp u + exp (-u) - 1 +
      r*(exp (u/r) + exp (-(u/r))) by linarith [add_one_le_exp u])

theorem poisson_exp_sum_le (A : Finset ℕ) {S L : ℝ} (hS : 0 ≤ S)
    {r : ℝ} (hr : 0 < r) (hL : |L| ≤ 1) (hrL : |L/r| ≤ 1) :
    ∑ j ∈ A, poissonMass S j * exp |L*((j:ℝ)-S)| ≤
      2*exp (S*L^2)-1+2*r*exp (S*(L/r)^2) := by
  let g (j : ℕ) := poissonMass S j *
    (exp (L*((j:ℝ)-S)) + exp ((-L)*((j:ℝ)-S)) - 1 +
      r*(exp ((L/r)*((j:ℝ)-S)) + exp ((-L/r)*((j:ℝ)-S))))
  have sum_g : HasSum g (poissonMGF S L + poissonMGF S (-L) - 1 +
      r*(poissonMGF S (L/r) + poissonMGF S (-L/r))) := by
    have z := (((poissonMGF_hasSum S L).add (poissonMGF_hasSum S (-L))).sub
      (poisson_hasSum S)).add (((poissonMGF_hasSum S (L/r)).add
        (poissonMGF_hasSum S (-L/r))).mul_left r)
    convert z using 1
    funext j
    dsimp only [g,Pi.add_apply,Pi.sub_apply]
    ring
  have dominated (j : ℕ) : poissonMass S j * exp |L*((j:ℝ)-S)| ≤ g j := by
    apply mul_le_mul_of_nonneg_left _ (by unfold poissonMass; positivity)
    have eq : L/r*((j:ℝ)-S) = L*((j:ℝ)-S)/r := by ring
    simpa only [neg_mul, neg_div, eq] using abs_exp_le (L*((j:ℝ)-S)) hr
  have mgf {t : ℝ} (h : |t| ≤ 1) : poissonMGF S t ≤ exp (S*t^2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_exp_sub_one_sub_id_le h)) hS)
  calc
    _ ≤ ∑ j ∈ A, g j := sum_le_sum fun j _ => dominated j
    _ ≤ _ := by
      have h := sum_g.summable.sum_le_tsum A (fun j _ =>
        (show 0 ≤ poissonMass S j * exp |L*((j:ℝ)-S)| by unfold poissonMass; positivity).trans (dominated j))
      rw [sum_g.tsum_eq] at h
      refine h.trans ?_
      have a := mgf hL
      have b := mgf (by simpa only [abs_neg] using hL : |-L| ≤ 1)
      have c := mgf hrL
      have d := mgf (by simpa only [neg_div,abs_neg] using hrL : |-L/r| ≤ 1)
      simp only [neg_div,neg_sq] at b d ⊢
      linarith [mul_le_mul_of_nonneg_left c hr.le,mul_le_mul_of_nonneg_left d hr.le]

def saddleExponent (S β C : ℝ) (j : ℕ) : ℝ := 2*β*((j:ℝ)-S)+C*((j:ℝ)^2-S^2)

theorem saddleExponent_paper {S β C k x : ℝ} (b : ℕ) (hβ : β*S = S^2/k)
    (hC : C = (b:ℝ)^2/(2*x)-1/k) (j : ℕ) :
    saddleExponent S β C j =
      2*β*j + C*(j:ℝ)^2 - β*S - (b:ℝ)^2*S^2/(2*x) := by
  unfold saddleExponent
  rw [hC]
  linear_combination -hβ

def saddleRate (S β C : ℝ) : ℝ := 2 * |β| + 11*S * |C|

theorem saddleExponent_le {S β C : ℝ} (hS : 0 ≤ S) {j : ℕ} (hj : (j:ℝ) ≤ 10*S) :
    saddleExponent S β C j ≤ saddleRate S β C * |(j:ℝ)-S| := by
  rw [saddleExponent, saddleRate, show (j:ℝ)^2-S^2 = ((j:ℝ)+S)*((j:ℝ)-S) by ring]
  have h₁ : 2*β*((j:ℝ)-S) ≤ 2 * |β| * |(j:ℝ)-S| := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h₂ : C*((j:ℝ)+S)*((j:ℝ)-S) ≤ 11*S * |C| * |(j:ℝ)-S| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hS), mul_comm |C|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg C))
      (abs_nonneg _)
  rw [← mul_assoc, add_mul]
  exact add_le_add h₁ h₂

/-- The Poisson sum is bounded by `1+o(1)` even when the mean diverges. -/
theorem sparse_poisson_window {S β C err : ℕ → ℝ} {A : ℕ → Finset ℕ}
    (hS : ∀ᶠ i in atTop, 0 ≤ S i)
    (size : ∀ᶠ i in atTop, ∀ j ∈ A i, (j:ℝ) ≤ 10*S i)
    (rate : Tendsto (fun i => saddleRate (S i) (β i) (C i)) atTop (𝓝 0))
    (var : Tendsto (fun i => S i * (saddleRate (S i) (β i) (C i))^2) atTop (𝓝 0))
    (error : Tendsto err atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      ∑ j ∈ A i, poissonMass (S i) j * exp (saddleExponent (S i) (β i) (C i) j + err i) ≤ 1+ε := by
  let L i := saddleRate (S i) (β i) (C i)
  let r := ε/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : ∀ᶠ i in atTop, |L i| ≤ 1 :=
    (rate.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))).mono fun _ h => h.le
  have hrsmall : ∀ᶠ i in atTop, |L i/r| ≤ 1 := by
    have h : Tendsto (fun i => L i/r) atTop (𝓝 0) := by
      simpa only [zero_div] using rate.div_const r
    exact (h.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))).mono fun _ h => h.le
  have hv : Tendsto (fun i => S i*(L i/r)^2) atTop (𝓝 0) := by
    simpa only [div_pow, ← mul_div_assoc,zero_div] using var.div_const (r^2)
  have bound : Tendsto (fun i => exp (err i)*(2*exp (S i*L i^2)-1+2*r*exp (S i*(L i/r)^2)))
      atTop (𝓝 (1+2*r)) := by
    simpa only [← exp_eq_exp_ℝ,exp_zero,mul_one,one_mul,show (2:ℝ)-1=1 by norm_num] using
      error.exp.mul (((var.exp.const_mul 2).sub (tendsto_const_nhds (x:=(1:ℝ)))).add
        (hv.exp.const_mul (2*r)))
  have strict : 1+2*r < 1+ε := by dsimp [r]; linarith
  filter_upwards [hS,size,hsmall,hrsmall,bound.eventually (gt_mem_nhds strict)]
    with i hi hA hl hrl hb
  calc
    _ = exp (err i) * ∑ j ∈ A i, poissonMass (S i) j * exp (saddleExponent (S i) (β i) (C i) j) := by
      simp_rw [exp_add, ← mul_assoc, mul_comm _ (exp (err i)), ← mul_sum]
    _ ≤ exp (err i) * ∑ j ∈ A i, poissonMass (S i) j * exp |L i*((j:ℝ)-S i)| := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine sum_le_sum fun j hj => ?_
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by unfold poissonMass; positivity)
      rw [abs_mul]
      exact (saddleExponent_le hi (hA j hj)).trans (mul_le_mul_of_nonneg_right (le_abs_self (L i)) (abs_nonneg _))
    _ ≤ _ := (mul_le_mul_of_nonneg_left (poisson_exp_sum_le _ hi hr hl hrl) (exp_pos _).le).trans hb.le

end Response.Zigzag.Replica.FibreRepair
