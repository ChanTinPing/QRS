module

public import Response.Regular.DotRegularLowKL
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

noncomputable section
open Real Finset Filter
open scoped Topology
open scoped Classical
namespace Response.Regular.LowDegree

/-- Both tails of an actual finite weighted experiment can be read from the
same all-real-parameter exponential domination. -/
theorem finite_chernoff_one {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (N p : ℝ)
    (mgf : ∀ t : ℝ, (∑ x, w x * exp (t * X x)) ≤ exp (N * log (1-p+p*exp t)))
    {y t : ℝ} (E : Ω → Prop) (hE : ∀ x, E x → t*y ≤ t*X x) :
    (∑ x, if E x then w x else 0) ≤ exp (N * log (1-p+p*exp t) -t*y) := by
  have h : (∑ x, (if E x then w x else 0)) * exp (t*y) ≤
      ∑ x, w x * exp (t * X x) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : E x
    · rw [ite_eq_left hx]
      exact mul_le_mul_of_nonneg_left ((exp_le_exp).2 (hE x hx)) (hw x)
    · rw [ite_eq_right hx,zero_mul]
      exact mul_nonneg (hw x) (exp_pos _).le
  rw [exp_sub]
  exact (le_div_iff₀ (exp_pos _)).2 (h.trans (mgf t))

theorem bernoulli_tilt_identity {q p : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hp1 : p < 1) :
    let t := log (q*(1-p)/(p*(1-q)))
    log (1-p+p*exp t) - t*q = - berKL q p := by
  dsimp only
  have pq : 0 < p*(1-q) := mul_pos hp (sub_pos.mpr hq1)
  have pr : 0 < q*(1-p) := mul_pos hq (sub_pos.mpr hp1)
  rw [exp_log (div_pos pr pq)]
  have e : 1-p+p*(q*(1-p)/(p*(1-q))) = (1-p)/(1-q) := by
    field_simp [hp.ne',show 1-q ≠ 0 by linarith]
    ring
  rw [e,Real.log_div (by linarith : 1-p ≠ 0) (by linarith : 1-q ≠ 0),
    Real.log_div pr.ne' pq.ne',Real.log_mul hq.ne' (by linarith : 1-p ≠ 0),
    Real.log_mul hp.ne' (by linarith : 1-q ≠ 0)]
  unfold berKL klTerm
  ring

theorem bernoulli_tilt_nonneg {q p : ℝ} (_hq : 0 < q) (hq1 : q < 1)
    (hp : 0 < p) (hpq : p ≤ q) :
    0 ≤ log (q*(1-p)/(p*(1-q))) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ (mul_pos hp (sub_pos.mpr hq1)),one_mul]
  nlinarith

theorem bernoulli_tilt_nonpos {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hp1 : p < 1) (hqp : q ≤ p) :
    log (q*(1-p)/(p*(1-q))) ≤ 0 := by
  have hq1 : 0 < 1-q := by linarith
  apply Real.log_nonpos (div_nonneg (mul_nonneg hq.le (by linarith)) (mul_nonneg hp.le hq1.le))
  rw [div_le_iff₀ (mul_pos hp hq1),one_mul]
  nlinarith

theorem finite_bernoulli_tail_interior {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (N p q : ℝ) (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
    (mgf : ∀ t : ℝ, (∑ x, w x * exp (t * X x)) ≤ exp (N * log (1-p+p*exp t))) :
    (p ≤ q → ∑ x, (if N*q ≤ X x then w x else 0) ≤ exp (-N * berKL q p)) ∧
    (q ≤ p → ∑ x, (if X x ≤ N*q then w x else 0) ≤ exp (-N * berKL q p)) := by
  let t := log (q*(1-p)/(p*(1-q)))
  have e := bernoulli_tilt_identity hq hq1 hp hp1
  change log (1-p+p*exp t)-t*q = -berKL q p at e
  have eq : N * log (1-p+p*exp t)-t*(N*q) = -N*berKL q p := by
    linear_combination N*e
  constructor
  · intro h
    have ht : 0 ≤ t := bernoulli_tilt_nonneg hq hq1 hp h
    simpa only [eq] using finite_chernoff_one w X hw N p mgf (y := N*q) (t := t)
      (fun x => N*q ≤ X x) (fun x hx => mul_le_mul_of_nonneg_left hx ht)
  · intro h
    have ht : t ≤ 0 := bernoulli_tilt_nonpos hq hp hp1 h
    simpa only [eq] using finite_chernoff_one w X hw N p mgf (y := N*q) (t := t)
      (fun x => X x ≤ N*q) (fun x hx => mul_le_mul_of_nonpos_left hx ht)


theorem continuous_berKL (p : ℝ) : Continuous (fun q => berKL q p) := by
  unfold berKL klTerm
  fun_prop

theorem finite_bernoulli_tail {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (N p q : ℝ) (hN : 0 ≤ N) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (mgf : ∀ t : ℝ, (∑ x, w x * exp (t * X x)) ≤ exp (N * log (1-p+p*exp t))) :
    (p ≤ q → (∑ x, (if N*q ≤ X x then w x else 0)) ≤ exp (-N * berKL q p)) ∧
    (q ≤ p → (∑ x, (if X x ≤ N*q then w x else 0)) ≤ exp (-N * berKL q p)) := by
  rcases hq.eq_or_lt with h | h
  · subst q
    constructor
    · intro h; linarith
    intro _
    have hc : Continuous (fun r : ℝ => exp (-N * berKL r p)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_berKL p))
    apply ge_of_tendsto (hc.continuousAt.continuousWithinAt (s := Set.Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds hp)] with r hr hr'
    have hr0 : 0 < r := hr
    have hr1 : r < p := hr'
    refine le_trans ?_ ((finite_bernoulli_tail_interior w X hw N p r hp hp1 hr0 (hr1.trans hp1) mgf).2 hr1.le)
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : X a ≤ N*0
    · rw [ite_eq_left ha,ite_eq_left (ha.trans (mul_le_mul_of_nonneg_left hr0.le hN))]
    · rw [ite_eq_right ha]
      by_cases hb : X a ≤ N*r
      · simpa only [ite_eq_left hb] using hw a
      · rw [ite_eq_right hb]
  · rcases hq1.eq_or_lt with h1 | h1
    · subst q
      constructor
      · intro _
        have hc : Continuous (fun r : ℝ => exp (-N * berKL r p)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_berKL p))
        apply ge_of_tendsto (hc.continuousAt.continuousWithinAt (s := Set.Iio (1:ℝ)))
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (Ioi_mem_nhds hp1)] with r hr hr'
        have hr1 : r < 1 := hr
        have hr0 : p < r := hr'
        refine le_trans ?_ ((finite_bernoulli_tail_interior w X hw N p r hp hp1 (hp.trans hr0) hr1 mgf).1 hr0.le)
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : N*1 ≤ X a
        · rw [ite_eq_left ha,ite_eq_left ((mul_le_mul_of_nonneg_left hr1.le hN).trans ha)]
        · rw [ite_eq_right ha]
          by_cases hb : N*r ≤ X a
          · simpa only [ite_eq_left hb] using hw a
          · rw [ite_eq_right hb]
      · intro h; linarith
    · exact finite_bernoulli_tail_interior w X hw N p q hp hp1 h h1 mgf


theorem finite_berKL_tail {Ω : Type*} [Fintype Ω] (w q : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1)
    (N p u : ℝ) (hN : 0 ≤ N) (hp : 0 < p) (hp1 : p < 1)
    (mgf : ∀ t : ℝ, (∑ x, w x * exp (t * (N*q x))) ≤ exp (N * log (1-p+p*exp t))) :
    (∑ x, if u ≤ N*berKL (q x) p then w x else 0) ≤ 2*exp (-u) := by
  let Left := univ.filter (fun x => u ≤ N*berKL (q x) p ∧ q x ≤ p)
  let Right := univ.filter (fun x => u ≤ N*berKL (q x) p ∧ p < q x)
  have left : ∑ x ∈ Left, w x ≤ exp (-u) := by
    by_cases he : Left.Nonempty
    · obtain ⟨a,ha,hm⟩ := Finset.exists_max_image Left q he
      have ha' : u ≤ N*berKL (q a) p ∧ q a ≤ p := (Finset.mem_filter.mp ha).2
      have hsub : Left ⊆ univ.filter (fun x => N*q x ≤ N*q a) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨mem_univ _,mul_le_mul_of_nonneg_left (hm x hx) hN⟩
      calc
        _ ≤ ∑ x ∈ univ.filter (fun x => N*q x ≤ N*q a), w x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)
        _ ≤ exp (-N * berKL (q a) p) := by
          rw [Finset.sum_filter]
          exact (finite_bernoulli_tail w (fun x => N*q x) hw N p (q a) hN hp hp1 (hq a).1 (hq a).2 mgf).2 ha'.2
        _ ≤ _ := (exp_le_exp).2 (by linarith [ha'.1])
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
      positivity
  have right : ∑ x ∈ Right, w x ≤ exp (-u) := by
    by_cases he : Right.Nonempty
    · obtain ⟨a,ha,hm⟩ := Finset.exists_min_image Right q he
      have ha' : u ≤ N*berKL (q a) p ∧ p < q a := (Finset.mem_filter.mp ha).2
      have hsub : Right ⊆ univ.filter (fun x => N*q a ≤ N*q x) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨mem_univ _,mul_le_mul_of_nonneg_left (hm x hx) hN⟩
      calc
        _ ≤ ∑ x ∈ univ.filter (fun x => N*q a ≤ N*q x), w x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)
        _ ≤ exp (-N * berKL (q a) p) := by
          rw [Finset.sum_filter]
          exact (finite_bernoulli_tail w (fun x => N*q x) hw N p (q a) hN hp hp1 (hq a).1 (hq a).2 mgf).1 ha'.2.le
        _ ≤ _ := (exp_le_exp).2 (by linarith [ha'.1])
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
      positivity
  have e : (∑ x, if u ≤ N*berKL (q x) p then w x else 0) =
      (∑ x ∈ Left, w x)+(∑ x ∈ Right, w x) := by
    unfold Left Right
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : u ≤ N*berKL (q x) p <;> by_cases h' : q x ≤ p <;>
      simp [h,h',show p < q x ↔ ¬ q x ≤ p by exact lt_iff_not_ge]
  rw [e,two_mul]
  exact add_le_add left right


/-- A fixed positive gap below the unit tail exponent buys a bounded
exponential moment, with no dependence on the experiment size. -/
theorem finite_exponential_moment_of_tail {Ω : Type*} [Fintype Ω]
    (w T : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hT : ∀ x, 0 ≤ T x)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (tail : ∀ u : ℕ, (∑ x, if (u:ℝ) ≤ T x then w x else 0) ≤ 2*exp (-(u:ℝ))) :
    ∑ x, w x * exp (a*T x) ≤ 2 * exp a / (1-exp (a-1)) := by
  let b (x : Ω) := ⌊T x⌋₊
  let M := (∑ x, b x)+1
  let r := exp (a-1)
  have hr : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := by
    change exp (a-1) < 1
    simpa only [exp_zero] using (exp_lt_exp).2 (show a-1 < (0:ℝ) by linarith)
  have mem (x : Ω) : b x ∈ range M := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Finset.single_le_sum (f := b) (fun y _ => Nat.zero_le _) (mem_univ x)
  calc
    _ ≤ ∑ x, ∑ u ∈ range M, (if (u:ℝ) ≤ T x then w x else 0) * exp (a*((u:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro x _
      have blo : ↑(b x) ≤ T x := Nat.floor_le (hT x)
      have bhi : T x < ↑(b x)+1 := Nat.lt_floor_add_one (T x)
      calc
        _ ≤ w x * exp (a*((b x:ℝ)+1)) :=
          mul_le_mul_of_nonneg_left ((exp_le_exp).2 (mul_le_mul_of_nonneg_left bhi.le ha)) (hw x)
        _ = (if (b x:ℝ) ≤ T x then w x else 0) * exp (a*((b x:ℝ)+1)) := by rw [ite_eq_left blo]
        _ ≤ _ := by
          refine Finset.single_le_sum (f := fun u : ℕ =>
            (if (u:ℝ) ≤ T x then w x else 0)*exp (a*((u:ℝ)+1))) (fun u _ => ?_) (mem x)
          apply mul_nonneg _ (exp_pos _).le
          split_ifs
          · exact hw x
          · exact le_rfl
    _ = ∑ u ∈ range M, (∑ x, if (u:ℝ) ≤ T x then w x else 0) * exp (a*((u:ℝ)+1)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul ..).symm
    _ ≤ ∑ u ∈ range M, (2*exp (-(u:ℝ))) * exp (a*((u:ℝ)+1)) := by
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (tail u) (exp_pos _).le
    _ = (2*exp a) * ∑ u ∈ range M, r^u := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      unfold r
      rw [← exp_natCast_mul, mul_assoc 2,← exp_add,mul_assoc 2,← exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have summ := summable_geometric_of_lt_one hr hr1
      simpa only [tsum_geometric_of_lt_one hr hr1,one_div] using
        summ.sum_le_tsum (range M) (fun i _ => pow_nonneg hr i)

#print axioms finite_exponential_moment_of_tail
#print axioms finite_berKL_tail
end Response.Regular.LowDegree