module

public import Response.SATModel.Gate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
open Finset MeasureTheory Filter Real
open scoped BigOperators Topology

/-!
The cost of exchanging one random constraint. All powers are evaluated
at the *same* posterior distribution on masks. Only the new query
uses a fresh pair of prior samples.
-/

noncomputable section
namespace Response.SATModel.Upper
open ER (UnitInterval Law)
open SAT (Input independent)

variable {q : ℝ} {P : Law}

def coeff (q : ℝ) (j : ℕ) := q^(j+1)/(j+1)

theorem coeff_nn (hq : 0 ≤ q) (j : ℕ) : 0 ≤ coeff q j :=
  div_nonneg (pow_nonneg hq _) (by positivity)

theorem coeff_sum (hq : q ∈ Set.Ioo (0:ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun j => coeff q j*x^(j+1)) (stayCost q x) := by
  have hl : |q*x| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hq.1.le hx.1)]
    exact (mul_le_of_le_one_right hq.1.le hx.2).trans_lt hq.2
  apply (hasSum_pow_div_log_of_abs_lt_one hl).congr_fun
  intro j
  rw [coeff,mul_pow,div_mul_eq_mul_div]

def pair (p : Input) : UnitInterval :=
  ⟨p.1.val*p.2.val,unit_mul p.1.property p.2.property⟩

theorem pair_cont : Continuous pair := by unfold pair; fun_prop

def onePrice (P : Law) (q x : ℝ) :=
  ∫ p, stayCost q ((pair p).val*x) ∂independent P P

theorem one_sum (P : Law) (hq : q ∈ Set.Ioo (0:ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun j => coeff q j * (moment P (j+1)^2 * x^(j+1))) (onePrice P q x) := by
  have hq' : Summable (coeff q) :=
    (hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hq.1.le).trans_lt hq.2)).summable
  have hpair (p : Input) := unit_mul (pair p).property hx
  let f := fun (j : ℕ) (p : Input) => coeff q j * ((pair p).val*x)^(j+1)
  have hs : HasSum (fun j => ∫ p, f j p ∂independent P P) (onePrice P q x) := by
    apply hasSum_integral_of_dominated_convergence (F := f) (fun j _ => coeff q j)
    · intro j
      exact (show Continuous (f j) by unfold f pair; fun_prop).aestronglyMeasurable
    · intro j
      exact Eventually.of_forall fun p => by
        have h := hpair p
        rw [norm_of_nonneg (mul_nonneg (coeff_nn hq.1.le j) (pow_nonneg h.1 (j+1)))]
        exact mul_le_of_le_one_right (coeff_nn hq.1.le j) (pow_le_one₀ h.1 h.2)
    · exact Eventually.of_forall fun _ => hq'
    · exact integrable_const _
    · exact Eventually.of_forall fun p => coeff_sum hq (hpair p)
  apply hs.congr_fun
  intro j
  simp only [f,pair,mul_pow,integral_const_mul,integral_mul_const,independent]
  rw [integral_prod_mul (fun u : UnitInterval => u.val^(j+1))
    (fun u : UnitInterval => u.val^(j+1)),sq]
  rfl

def edgePrice (P : Law) : ℝ := ∑' j : ℕ, moment P (j+1)^3 / (j+1)

theorem moment_summable (h : SAT.Regular P) : Summable (moment P) :=
  summable_of_sum_range_le (fun n => (moment_mem P n).1)
    ((power_budget (C := invMoment P)).mpr ⟨h,le_rfl⟩)

theorem edge_sum (h : SAT.Regular P) :
    HasSum (fun j : ℕ => moment P (j+1)^3 / (j+1)) (edgePrice P) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le ?_ ?_
    ((summable_nat_add_iff 1).mpr (moment_summable h)))
  · intro j
    exact div_nonneg (pow_nonneg (moment_mem P _).1 _) (by positivity)
  · intro j
    have hm := moment_mem P (j+1)
    apply (div_le_self (pow_nonneg hm.1 3) (by simp : (1:ℝ) ≤ (j:ℝ)+1)).trans
    simpa using pow_le_pow_of_le_one hm.1 hm.2 (show 1 ≤ 3 by decide)

theorem expect_sum {I : Type} [Fintype I] {f : I → ℕ → ℝ} {g : I → ℝ}
    (h : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun j => 𝔼 i, f i j) (𝔼 i, g i) := by
  simp only [expect_eq_sum_div_card]
  exact (hasSum_sum fun i _ => h i).div_const _

theorem query_price {I B : Type} [Fintype I] [Fintype B] (μ : Mix B)
    (f : B → I → ℝ) (hf : ∀ a i, f a i ∈ Set.Icc (0:ℝ) 1)
    (hP : SAT.Regular P) (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    3*(𝔼 i, onePrice P q (μ.mean fun a => f a i)) ≤
      (𝔼 c : Fin 3 → I, stayCost q (μ.mean (triple f c))) + 2*edgePrice P := by
  let x := fun i => μ.mean fun a => f a i
  let y := fun c => μ.mean (triple f c)
  have hx (i : I) : x i ∈ Set.Icc (0:ℝ) 1 := μ.unit (fun a => hf a i)
  have hy (c : Fin 3 → I) : y c ∈ Set.Icc (0:ℝ) 1 := μ.unit fun a =>
    ⟨prod_nonneg (fun _ _ => (hf a _).1),
      prod_le_one₀ (fun _ _ => (hf a _).1) (fun _ _ => (hf a _).2)⟩
  have hleft := expect_sum (fun i => one_sum P hq (hx i))
  have hright := expect_sum (fun c => coeff_sum hq (hy c))
  apply hasSum_le _ (hleft.mul_left 3) (hright.add ((edge_sum hP).mul_left 2))
  intro j
  have hr := (moment_mem P (j+1)).1
  have h := mul_le_mul_of_nonneg_left
    (cube μ f (fun a i => (hf a i).1) (j+1) hr) (coeff_nn hq.1.le j)
  have hcost : coeff q j * moment P (j+1)^3 ≤ moment P (j+1)^3 / (j+1) := by
    rw [coeff,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg hr _) (pow_le_one₀ hq.1.le hq.2.le)) (by positivity)
  simp only [x,y,← mul_expect]
  linarith only [h,hcost]

#print axioms query_price
end Response.SATModel.Upper
