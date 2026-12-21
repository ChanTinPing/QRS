module

public import Response.SATModel.Window
@[expose] public section

/-!
# Uniform weighted approximations for the physical readouts

Truncate a real geometric series before taking the ordinary power.
The error is charged to the inverse survival of one arm. The same
weight works for the site cost and a marked logarithm.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset Filter
open ER (Law UnitInterval)
open SAT (Input W update force fullValue)
open scoped Topology

def stop (p : UnitInterval) (u : Input) := W u.1.val (p.val*u.2.val)

def site (u : Input) := -log (W u.1.val u.2.val)

def outcome (j : ℕ) (u : Input) := (SAT.report u.1 u.2).val^j

theorem stop_bounds (p : UnitInterval) (u : Input) :
    u.1.val ≤ stop p u ∧ stop p u ≤ 1 := by
  constructor
  · rw [stop,SAT.balance]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr u.1.property.2)
      (mul_nonneg p.property.1 u.2.property.1))
  · exact (SAT.alive u.1 (SAT.mult p u.2)).property.2

theorem stop_term (p : UnitInterval) : Term (stop p) := by
  have h := Term.second.scale p.val
  exact (Term.first.add h).sub (Term.first.mul h)

theorem site_obs {p : UnitInterval} (hp : 0 < p.val) {u : Input} (hu : Pos u) :
    -log (stop p u) = site u + obs p u := by
  have he : stop p u = join 1 u (p,fullValue) := by
    unfold stop W join fullValue
    dsimp; ring
  rw [he]; exact cost_plus hp hu

theorem stop_full (u : Input) : stop fullValue u = W u.1.val u.2.val := by
  simp [stop,fullValue]

def logTerm (p : UnitInterval) (n : ℕ) (u : Input) :=
  ∑ i ∈ range n, (1-stop p u)^(i+1)/((i:ℝ)+1)

theorem log_poly (p : UnitInterval) (n : ℕ) : Term (logTerm p n) := by
  unfold logTerm
  apply Term.sum (G := fun (i : ℕ) u => (1-stop p u)^(i+1)/((i:ℝ)+1))
  intro i
  simp_rw [div_eq_inv_mul]
  exact ((Term.one.sub (stop_term p)).pow _).scale _

theorem tail_log {u : Input} (hu : Pos u) (p : UnitInterval) (n : ℕ) :
    |-log (stop p u) - logTerm p n u| ≤ 1/((n:ℝ)+1) * tax u := by
  let r := 1 - stop p u
  have h0 : 0 ≤ r := sub_nonneg.mpr (stop_bounds p u).2
  have h1 : r < 1 := sub_lt_self _ (hu.1.trans_le (stop_bounds p u).1)
  have hs := hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0]; exact h1 : |r| < 1)
  have ht : HasSum (fun i : ℕ => r^(i+n+1)/(((i+n:ℕ):ℝ)+1))
      (-log (stop p u) - logTerm p n u) := by
    simpa only [r,sub_sub_cancel,logTerm] using (hasSum_nat_add_iff' n).2 hs
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (1/((n:ℝ)+1))
  rw [← ht.tsum_eq,abs_of_nonneg (tsum_nonneg (fun i => by positivity))]
  refine le_trans (b := 1/((n:ℝ)+1) * (1-r)⁻¹) ?_ ?_
  · rw [← hg.tsum_eq]
    refine ht.summable.tsum_le_tsum (fun i => ?_) hg.summable
    rw [one_div,inv_mul_eq_div]
    refine div_le_div₀ (pow_nonneg h0 _) (pow_le_pow_of_le_one h0 h1.le (by omega))
      (by positivity) ?_
    push_cast; linarith [(Nat.cast_nonneg (α := ℝ) i)]
  · dsimp only [r,tax,SATSign.invValue]
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [one_div] using one_div_le_one_div_of_le hu.1 (stop_bounds p u).1) (by positivity)

theorem site_approx : Approx site := by
  refine ⟨by unfold site W; fun_prop,logTerm fullValue,_,tendsto_one_div_add_atTop_nhds_zero_nat,
    fun n => by positivity,log_poly fullValue,?_⟩
  intro n u hu
  simpa only [stop_full,site] using tail_log hu fullValue n

theorem obs_approx {p : UnitInterval} (hp : 0 < p.val) : Approx (obs p) := by
  have he : Tendsto (fun n : ℕ => 1/((n:ℝ)+1) + 1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)) := by
    simpa only [add_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hm : Measurable (obs p) := by unfold obs SAT.report update force W; fun_prop
  refine ⟨hm,fun n u => logTerm p n u - logTerm fullValue n u,_,he,fun _ => by positivity,
    fun n => (log_poly p n).sub (log_poly fullValue n),?_⟩
  intro n u hu
  rw [add_mul,show obs p u - (logTerm p n u - logTerm fullValue n u) =
      (-log (stop p u)-logTerm p n u) - (-log (stop fullValue u) - logTerm fullValue n u)
        by rw [site_obs hp hu,stop_full]; unfold site; ring]
  exact (abs_sub _ _).trans (add_le_add (tail_log hu _ _) (tail_log hu _ _))

theorem tail_geo {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    r^(n+1) ≤ 1/((n:ℝ)+1) * (1-r)⁻¹ := by
  have h := card_nsmul_le_sum (range (n+1)) (fun i => r^i) (r^(n+1))
    (fun i hi => pow_le_pow_of_le_one h0 h1.le (mem_range.mp hi).le)
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  rw [one_div,← mul_inv_rev,← one_div]
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr h1) (by positivity))).2
  rw [show r^(n+1)*((1-r)*(n+1:ℝ)) = ((n+1:ℝ)*r^(n+1))*(1-r) by ring]
  apply (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h1.le)).trans
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg h0 _)

theorem pow_drop {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (j : ℕ) :
    1 - (1-s)^j ≤ (j:ℝ) * s := by
  have h := sum_le_card_nsmul (range j) (fun i => (1-s)^i) 1
    (fun i _ => pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self _ h0))
  rw [card_range,nsmul_eq_mul,mul_one] at h
  conv_lhs => rw [← geom_sum_mul_neg,sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right h h0

def geometric (n j : ℕ) (u : Input) :=
  (force u.1.val u.2.val * (∑ i ∈ range (n+1), (1-stop fullValue u)^i)) ^ j

theorem geometric_term (n j : ℕ) : Term (geometric n j) := by
  have hm : Term (fun u => force u.1.val u.2.val) :=
    (Term.one.sub Term.first).mul Term.second
  exact (hm.mul (Term.sum _ (G := fun (i : ℕ) u => (1-stop fullValue u)^i)
    (Term.one.sub (stop_term fullValue)).pow)).pow _

theorem outcome_approx (j : ℕ) : Approx (outcome j) := by
  have he : Tendsto (fun n : ℕ => (j:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (j:ℝ))
  have hm : Measurable (outcome j) := by unfold outcome SAT.report update force W; fun_prop
  refine ⟨hm,fun n => geometric n j,_,he,fun _ => by positivity,fun n => geometric_term n j,?_⟩
  intro n u hu
  let r := 1-stop fullValue u
  let x := (SAT.report u.1 u.2).val
  have hx := (SAT.report u.1 u.2).property
  have h0 : 0 ≤ r := sub_nonneg.mpr (stop_bounds fullValue u).2
  have h1 : r < 1 := sub_lt_self _ (hu.1.trans_le (stop_bounds fullValue u).1)
  have hy : x * (1-r) = force u.1.val u.2.val := by
    rw [show 1-r = W u.1.val u.2.val by simp [r,stop_full], mul_comm]
    exact SAT.cancel u.1.property hu.2.le
  have ht : geometric n j u = x^j*(1-r^(n+1))^j := by
    unfold geometric
    rw [← hy, ← mul_pow]
    congr 1
    rw [mul_assoc,mul_comm (1-r),geom_sum_mul_neg]
  have hb : r^(n+1) ≤ 1/((n:ℝ)+1)*tax u := by
    apply (tail_geo h0 h1 n).trans
    rw [show 1-r = stop fullValue u by unfold r; ring]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [one_div,tax,SATSign.invValue] using
        one_div_le_one_div_of_le hu.1 (stop_bounds fullValue u).1) (by positivity)
  have hr0 := pow_nonneg h0 (n+1)
  have hr1 := pow_le_one₀ h0 h1.le (n := n+1)
  have ha : 0 ≤ 1 - (1-r^(n+1))^j := sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr hr1) (sub_le_self _ hr0))
  dsimp only
  rw [ht, show outcome j u = x^j by rfl,show x^j-x^j*(1-r^(n+1))^j =
    x^j * (1-(1-r^(n+1))^j) by ring,abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 _) ha),
    mul_assoc (j:ℝ)]
  exact le_trans (mul_le_of_le_one_left ha (pow_le_one₀ hx.1 hx.2))
    ((pow_drop hr0 hr1 j).trans (mul_le_mul_of_nonneg_left hb (by positivity)))

#print axioms site_approx
#print axioms obs_approx
#print axioms outcome_approx
end Response.SATModel.Field
