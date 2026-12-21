module

public import Response.SATModel.Price
@[expose] public section

/-! Finite independent unary insertions, with deterministic old graph. -/
noncomputable section
namespace Response.SATModel.Upper
open Finset MeasureTheory Filter Real
open scoped BigOperators Topology
open ER (Law)
open SAT (Input independent)

variable {n k : ℕ} {P : Law}

def armStep (P : Law) (f : Priors n → ℝ) (A : Priors n) :=
  𝔼 l : Lit n, ∫ p, f (mark A l (pair p)) ∂independent P P

def roll (P : Law) (k : ℕ) (f : Priors n → ℝ) := (armStep P)^[k] f

variable {f g : Priors n → ℝ}

private theorem mark_cts (A : Priors n) (l : Lit n) :
    Continuous (fun p => mark A l (pair p)) :=
  (mark_cont l).comp (continuous_const.prodMk pair_cont)

theorem mark_int (P : Law) (hf : Continuous f) (A : Priors n) (l : Lit n) :
    Integrable (fun p => f (mark A l (pair p))) (independent P P) :=
  SAT.compact_int (hf.comp (mark_cts A l))

theorem armStep_cont (P : Law) (hf : Continuous f) : Continuous (armStep P f) := by
  unfold armStep
  simp_rw [expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro l _
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply continuous_iff_continuousAt.mpr
  intro A
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun B => (mark_int P hf B l).aestronglyMeasurable)
    (Eventually.of_forall fun B => Eventually.of_forall fun p => hC _ (Set.mem_univ _))
    (integrable_const _) ?_
  exact Eventually.of_forall fun p =>
    (hf.comp ((mark_cont l).comp (continuous_id.prodMk continuous_const))).continuousAt.tendsto

theorem roll_succ (P : Law) (k : ℕ) (f : Priors n → ℝ) :
    roll P (k+1) f = roll P k (armStep P f) := Function.iterate_succ_apply _ _ _

theorem roll_tail (P : Law) (k : ℕ) (f : Priors n → ℝ) :
    roll P (k+1) f = armStep P (roll P k f) := Function.iterate_succ_apply' _ _ _

theorem roll_cont (P : Law) (k : ℕ) (hf : Continuous f) : Continuous (roll P k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [roll_tail]; exact armStep_cont P ih

theorem roll_mono (P : Law) (k : ℕ) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ B, f B ≤ g B) : ∀ A, roll P k f A ≤ roll P k g A := by
  induction k with
  | zero => exact hle
  | succ k ih =>
    intro A
    rw [roll_tail,roll_tail]
    refine expect_le_expect (fun l _ => ?_)
    exact integral_mono (mark_int _ (roll_cont P k hf) _ _)
      (mark_int _ (roll_cont P k hg) _ _) (fun _ => ih _)

theorem roll_add (P : Law) (k : ℕ) (hf : Continuous f) (hg : Continuous g) (A : Priors n) :
    roll P k (fun B => f B + g B) A = roll P k f A + roll P k g A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    simp only [roll_tail,armStep,ih]
    simp_rw [integral_add (mark_int P (roll_cont P k hf) A _)
      (mark_int P (roll_cont P k hg) A _),expect_add_distrib]

theorem roll_mul (P : Law) (k : ℕ) (c : ℝ) (f : Priors n → ℝ) (A : Priors n) :
    roll P k (fun B => c*f B) A = c*roll P k f A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    simp only [roll_tail,armStep,ih,integral_const_mul,← mul_expect]

theorem roll_const [NeZero n] (P : Law) (k : ℕ) (c : ℝ) (A : Priors n) :
    roll P k (fun _ => c) A = c := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih => simp [roll_tail,armStep,ih]

theorem roll_sum [NeZero n] (P : Law) (k : ℕ) {I : Type} (s : Finset I)
    {v : I → Priors n → ℝ} (hc : ∀ i, Continuous (v i)) (A : Priors n) :
    roll P k (fun B => ∑ i ∈ s, v i B) A = ∑ i ∈ s, roll P k (v i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,roll_const]
  | @insert i s h ih =>
    simp only [sum_insert h]
    rw [roll_add _ _ (hc i) (continuous_finsetSum _ (fun j _ => hc j)),ih]

theorem roll_expect [NeZero n] (P : Law) (k : ℕ) {I : Type} [Fintype I]
    {v : I → Priors n → ℝ} (hc : ∀ i, Continuous (v i)) (A : Priors n) :
    roll P k (fun B => 𝔼 i, v i B) A = 𝔼 i, roll P k (v i) A := by
  simp only [expect_eq_sum_div_card,div_eq_inv_mul,roll_mul,roll_sum P k _ hc]

def fullStep (f : Cost n → ℝ) (C : Cost n) :=
  (2/3:ℝ)* f C + (1/3:ℝ)*(𝔼 c : Clause n, f (charge C c))

def dash (k : ℕ) (f : Cost n → ℝ) := fullStep^[k] f

theorem dash_tail (k : ℕ) (f : Cost n → ℝ) :
    dash (k+1) f = fullStep (dash k f) := Function.iterate_succ_apply' _ _ _

variable {q : ℝ}

theorem pressure_step [NeZero n] (hP : SAT.Regular P) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (C : Cost n) (A : Priors n) :
    fullStep (fun E => pressure q E A) C ≤ armStep P (pressure q C) A + 2*edgePrice P/3 := by
  let μ := tilted hq C A
  let v := fun l => μ.mean fun S => row C S l
  have hv (l : Lit n) : v l ∈ Set.Icc (0:ℝ) 1 := μ.unit (fun _ => test_mem _)
  have hh := query_price μ (row C) (fun _ _ => test_mem _) hP hq
  have hcue : pressure q C A - (𝔼 l, onePrice P q (v l)) ≤ armStep P (pressure q C) A := by
    let f := fun (l : Lit n) (p : Input) => stayCost q ((pair p).val * v l)
    have hf (l : Lit n) : Integrable (f l) (independent P P) := by
      apply SAT.compact_int
      unfold f stayCost
      apply Continuous.neg
      apply Continuous.log
      · unfold pair; fun_prop
      exact fun p => (strict_stay hq (unit_mul (pair p).property (hv l))).ne'
    rw [← Fintype.expect_const (ι := Lit n) (pressure q C A),← expect_sub_distrib]
    refine expect_le_expect fun l _ => ?_
    have h := integral_mono (μ := independent P P)
      ((integrable_const (pressure q C A)).sub (hf l))
      (mark_int P (pressure_cont hq C) A l) (fun p => mark_pressure hq C A l (pair p))
    simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_const _) (hf l)] at h
    simpa only [integral_const,probReal_univ,one_smul,onePrice,f] using h
  unfold fullStep
  simp only [charge_pressure hq,expect_sub_distrib,Fintype.expect_const]
  unfold v μ at *
  linarith only [hcue,hh]

/-- At each of k positions use a real clause with probability 1/3 and
otherwise a blank. This is compared to k independent soft unary requests
with the same old background. No interpolation time or derivative. -/
theorem pressure_walk [NeZero n] (hP : SAT.Regular P) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (k : ℕ) (C : Cost n) (A : Priors n) :
    dash k (fun E => pressure q E A) C ≤ roll P k (pressure q C) A + k * (2*edgePrice P/3) := by
  induction k generalizing C with
  | zero => simp [dash,roll]
  | succ k ih =>
    let z := 2*edgePrice P / 3
    have hc (c : Clause n) := pressure_cont hq (charge C c)
    have hr : Continuous (fun B => fullStep (fun E => pressure q E B) C) := by
      simp only [fullStep,expect_eq_sum_div_card]
      exact (continuous_const.mul (pressure_cont hq C)).add (continuous_const.mul
        ((continuous_finsetSum _ (fun c _ => hc c)).div_const _))
    have he := roll_mono P k hr ((armStep_cont P (pressure_cont hq C)).add
      (continuous_const (y := z))) (fun B => pressure_step hP hq C B) A
    change roll P k (fun B => (2/3:ℝ) * pressure q C B +
      (1/3:ℝ) * (𝔼 c : Clause n, pressure q (charge C c) B)) A ≤
      roll P k (fun B => armStep P (pressure q C) B + z) A at he
    have hcc : Continuous fun B => 𝔼 c : Clause n, pressure q (charge C c) B := by
      simp only [expect_eq_sum_div_card]
      exact (continuous_finsetSum _ (fun c _ => hc c)).div_const _
    rw [roll_add (f := fun B => (2/3:ℝ)*pressure q C B)
      (g := fun B => (1/3:ℝ)*(𝔼 c : Clause n, pressure q (charge C c) B))
      P k (continuous_const.mul (pressure_cont hq C))
      (continuous_const.mul hcc),
      roll_mul,roll_mul,roll_expect P k hc,roll_add (g := fun _ => z) P k (armStep_cont P (pressure_cont hq C))
        continuous_const,roll_const] at he
    have havg := expect_le_expect (s := univ) (fun c _ => ih (charge C c))
    rw [expect_add_distrib,Fintype.expect_const] at havg
    rw [dash_tail,fullStep,roll_succ,Nat.cast_succ]
    unfold z at he
    linarith only [he,havg,ih C]

#print axioms pressure_walk
end Response.SATModel.Upper
