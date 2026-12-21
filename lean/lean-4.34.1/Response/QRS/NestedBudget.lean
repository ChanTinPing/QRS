module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! A finite nested-record variance budget for critical tree readouts. -/

namespace Response.QRS.Nested
open Finset
variable {R S A : Type*} [Fintype R] [Fintype S] [DecidableEq S]

/-- The old record of a new record is `c r`. Preserve its probability mass. -/
noncomputable def weights (c : R → S) (w : R → ℝ) (s : S) : ℝ :=
  ∑ r, if c r = s then w r else 0

noncomputable def avg {U : Type*} [Fintype U] (w h : U → ℝ) : ℝ :=
  ∑ u, w u * h u

theorem avg_pull (c : R → S) (w : R → ℝ) (f : S → ℝ) :
    avg (weights c w) f = avg w (f ∘ c) := by
  unfold avg weights
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,Function.comp_apply]

/-- A coordinatewise conditional-expectation relation, written without
division by the mass of an old record. -/
def Bary (c : R → S) (w : R → ℝ) (p : R → A → ℝ) (q : S → A → ℝ) : Prop :=
  ∀ s a, (∑ r, if c r = s then w r * p r a else 0) = weights c w s * q s a

theorem bary_pull {c : R → S} {w : R → ℝ} {p : R → A → ℝ} {q : S → A → ℝ}
    (h : Bary c w p q) (a : A) (f : S → ℝ) :
    avg w (fun r => f (c r) * p r a) = avg (weights c w) (fun s => f s * q s a) := by
  unfold avg
  conv_rhs =>
    arg 2
    intro s
    rw [mul_left_comm,←h s a]
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,mul_left_comm]

theorem weighted_linear_cancel [Fintype A]
    {c : R → S} {w : R → ℝ} {p : R → A → ℝ} {q : S → A → ℝ}
    (h : Bary c w p q) (G : S → A → ℝ) :
    avg w (fun r => ∑ a, G (c r) a * (p r a - q (c r) a)) = 0 := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  change avg w (fun r => G (c r) a * (p r a - q (c r) a)) = 0
  have e1 := bary_pull h a (fun s => G s a)
  have e2 := avg_pull c w (fun s => G s a * q s a)
  simpa only [avg, mul_sub, sum_sub_distrib, Function.comp_apply] using sub_eq_zero.mpr (e1.trans e2)

section Trace
variable [Fintype A]
  {c : R → S} {w : R → ℝ} {p : R → A → ℝ} {q : S → A → ℝ}

/-- Conditional covariance trace. For probability vectors it is exactly
the total mass of ordered off-diagonal answer pairs. -/
noncomputable def covTrace (x : A → ℝ) : ℝ := ∑ a, x a * (1-x a)

noncomputable def sqGap (x y : A → ℝ) : ℝ := ∑ a, (x a-y a)^2

/-- Trace drops by the *actual* mean squared motion of the posterior
between coarse and fine records; no rate or conditioning on good
records is assumed. -/
theorem trace_drop (h : Bary c w p q) :
    avg (weights c w) (fun s => covTrace (q s)) - avg w (fun r => covTrace (p r)) =
      avg w (fun r => sqGap (p r) (q (c r))) := by
  rw [avg_pull]
  have he (r : R) (a : A) :
      q (c r) a * (1-q (c r) a) - p r a * (1-p r a) =
        (p r a-q (c r) a)^2 + (2*q (c r) a-1)*(p r a-q (c r) a) := by ring
  simp only [avg,covTrace,sqGap,←sum_sub_distrib,←mul_sub,Function.comp_apply,he,
    sum_add_distrib,mul_add]
  have hc := weighted_linear_cancel h (fun s a => 2*q s a-1)
  unfold avg at hc
  rw [hc,add_zero]

/-- A pointwise Taylor remainder controlled by squared motion gives an
unconditional bound using the same covariance budget. -/
theorem test_change (h : Bary c w p q) (hw : ∀ r, 0 ≤ w r)
    (f : (A → ℝ) → ℝ) (G : S → A → ℝ) (C : ℝ)
    (hT : ∀ r, |f (p r) - f (q (c r)) -
        ∑ a, G (c r) a * (p r a - q (c r) a)| ≤ C * sqGap (p r) (q (c r))) :
    |avg w (fun r => f (p r)) - avg (weights c w) (fun s => f (q s))| ≤
      C * (avg (weights c w) (fun s => covTrace (q s)) - avg w (fun r => covTrace (p r))) := by
  rw [trace_drop h, avg_pull]
  let diff (r : R) := f (p r) - f (q (c r)) -
        ∑ a, G (c r) a * (p r a - q (c r) a)
  have d : avg w diff = avg w (fun r => f (p r)) - avg w (fun r => f (q (c r))) := by
    have e := weighted_linear_cancel h G
    simp only [avg,mul_sub,sum_sub_distrib] at e
    have ee := congrArg (fun z => (∑ x, w x * f (p x)) - (∑ x, w x * f (q (c x))) - z) e
    simpa only [diff,avg,mul_sub,sum_sub_distrib,sub_zero] using ee
  change |avg w (fun r => f (p r)) - avg w (fun r => f (q (c r)))| ≤ _
  rw [←d]
  calc
    _ ≤ ∑ r, |w r * diff r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, w r * (C * sqGap (p r) (q (c r))) := by
      apply sum_le_sum
      intro r _
      rw [abs_mul, abs_of_nonneg (hw r)]
      exact mul_le_mul_of_nonneg_left (hT r) (hw r)
    _ = _ := by simp only [avg,mul_left_comm,←mul_sum]


/-- Coarsening computed from the actual nested records. At zero mass the
posterior convention is irrelevant. -/
noncomputable def coarse (c : R → S) (w : R → ℝ) (p : R → A → ℝ) (s : S) (a : A) : ℝ :=
  (∑ r, if c r = s then w r * p r a else 0) / weights c w s

omit [Fintype S] [Fintype A] in
theorem coarse_bary (c : R → S) (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (p : R → A → ℝ) : Bary c w p (coarse c w p) := by
  intro s a
  by_cases h : weights c w s = 0
  · have he : ∑ r, (if c r = s then w r else 0) = 0 := h
    have hnon (r : R) : 0 ≤ (if c r=s then w r else 0) := by
      split
      · exact hw r
      · exact le_rfl
    have hz := (sum_eq_zero_iff_of_nonneg (fun r _ => hnon r)).mp he
    rw [h,zero_mul]
    apply sum_eq_zero
    intro r _
    by_cases hr : c r=s
    · have hh := hz r (mem_univ r)
      rw [ite_eq_left hr] at hh ⊢
      rw [hh,zero_mul]
    · rw [ite_eq_right hr]
  · rw [coarse,mul_comm,div_mul_cancel₀ _ h]

end Trace

section TraceDerived
variable [Fintype A]
  {c : R → S} {w : R → ℝ} {p : R → A → ℝ} {q : S → A → ℝ}

theorem sqGap_nonneg (x y : A → ℝ) : 0 ≤ sqGap x y :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem trace_antitone (h : Bary c w p q) (hw : ∀ r, 0 ≤ w r) :
    avg w (fun r => covTrace (p r)) ≤ avg (weights c w) (fun s => covTrace (q s)) := by
  apply sub_nonneg.mp
  rw [trace_drop h]
  exact sum_nonneg (fun r _ => mul_nonneg (hw r) (sqGap_nonneg _ _))

/-- A genuine pair readout has a quadratic one-step estimate, with
constant 1/2, without an analytic remainder assumption. -/
theorem pair_change [DecidableEq A] (h : Bary c w p q) (hw : ∀ r, 0 ≤ w r)
    (a b : A) (hab : a ≠ b) :
    |avg w (fun r => p r a * p r b) -
      avg (weights c w) (fun s => q s a * q s b)| ≤
      (1/2) * (avg (weights c w) (fun s => covTrace (q s)) - avg w (fun r => covTrace (p r))) := by
  refine test_change h hw (fun x => x a * x b)
    (fun s x => (if x=a then q s b else 0) + if x=b then q s a else 0) (1/2) ?_
  intro r
  have e (x : A) : ((if x=a then q (c r) b else 0) + if x=b then q (c r) a else 0) *
      (p r x-q (c r) x) =
        (if x=a then q (c r) b * (p r x-q (c r) x) else 0) +
        if x=b then q (c r) a * (p r x-q (c r) x) else 0 := by
    rw [add_mul]
    congr 1 <;> (split <;> simp)
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  have e' : p r a * p r b - q (c r) a * q (c r) b -
      (q (c r) b * (p r a-q (c r) a) + q (c r) a * (p r b-q (c r) b)) =
        (p r a-q (c r) a)*(p r b-q (c r) b) := by ring
  rw [e']
  have hl := sum_le_sum_of_subset_of_nonneg
    (show ({a,b} : Finset A) ⊆ univ by simp)
    (fun x _ _ => sq_nonneg (p r x-q (c r) x))
  rw [sum_pair hab] at hl
  apply abs_le.mpr
  constructor <;> dsimp only [sqGap] <;>
    nlinarith [sq_nonneg ((p r a-q (c r) a)+(p r b-q (c r) b)),
      sq_nonneg ((p r a-q (c r) a)-(p r b-q (c r) b))]

end TraceDerived


/-- Any block bound budgets each time step inside it. This combines
nested comparison with a periodic argument without assuming the
particular periodic block estimate. -/
theorem step_budget_of_block {V : ℕ → ℝ} (hV : Antitone V)
    {f : ℕ → ℝ} {C L : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ n, |f (n+1) - f n| ≤ C*(V n - V (n+1)))
    {i j n : ℕ} (hi : i ≤ n) (hj : n+1 ≤ j)
    (hblock : V i - V j ≤ L) : |f (n+1)-f n| ≤ C*L := by
  exact (hstep n).trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub (hV hi) (hV hj)).trans hblock) hC)

/-- For nested posterior vectors with total mass one, covariance trace
can be computed simply as the probability of two conditional copies
being distinct. -/
theorem covTrace_pair_sum [Fintype A] [DecidableEq A] (q : A → ℝ)
    (hq : ∑ a, q a = 1) :
    covTrace q = ∑ a, ∑ b, if a = b then 0 else q a * q b := by
  unfold covTrace
  apply sum_congr rfl
  intro a _
  have e (b : A) : (if a=b then 0 else q a*q b) =
      q a*q b - if a=b then q a*q b else 0 := by
    split <;> simp
  simp only [e,sum_sub_distrib,←mul_sum,hq,mul_one,sum_ite_eq,mem_univ,ite_true]
  ring

end Response.QRS.Nested
