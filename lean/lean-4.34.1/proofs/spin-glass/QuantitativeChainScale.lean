module

public import ChainOrder
@[expose] public section

/-!
# The scale sum for every positive inverse temperature

Only the tail needs a geometric majorant when log (β/4) is small.
For larger inverse temperatures the stated majorant holds from the
first term and has its original constant.
-/

namespace QuantitativeChain
open MeasureTheory Real Filter Topology Scales ChainOrder
noncomputable section

variable {β d ρ σ : ℝ}

theorem summable (hb : 0 < β) (hd : 0 < d) (hρ : 0 < ρ) (hu : ρ < 1) :
    Summable (term β d ρ) := by
  let c := d*log 2/2
  have hc : 0 < c := by unfold c; exact half_pos (mul_pos hd (log_pos (by norm_num)))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hu
  have hv : Tendsto (fun j : ℕ => log (β/4*exp (d*log 2/ρ^j))*ρ^j)
      atTop (𝓝 (d*log 2)) := by
    have he (j : ℕ) : log (β/4*exp (d*log 2/ρ^j))*ρ^j = log (β/4)*ρ^j + d*log 2 := by
      rw [log_mul (by positivity) (by positivity), log_exp, add_mul,
        div_mul_cancel₀ _ (pow_pos hρ _).ne']
    simp_rw [he]
    simpa using (ht.const_mul (log (β/4))).add_const (d*log 2)
  have hr := summable_geometric_of_lt_one (show 0 ≤ eighth ρ from sqrt_nonneg _)
    (ratio_lt_one hρ hu)
  refine Summable.of_norm_bounded_eventually_nat (hr.mul_left (√50 / eighth c)) ?_
  have h₁ : Tendsto (fun j : ℕ => 32*ρ^j) atTop (𝓝 (0:ℝ)) :=
    by simpa using ht.const_mul 32
  have h₂ : c < d * log 2 := by unfold c at *; linarith
  filter_upwards [h₁.eventually (gt_mem_nhds hc), hv.eventually (lt_mem_nhds h₂)] with j hj hk
  have hl : 32 ≤ log (β/4*exp (d*log 2/ρ^j)) :=
    le_of_mul_le_mul_right (hj.trans hk).le (pow_pos hρ j)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ term β d ρ j from sqrt_nonneg _)]
  exact geometric hρ hc hl (hk.le.trans (mul_le_mul_of_nonneg_right
    (by nlinarith : log (β/4*exp (d*log 2/ρ^j)) ≤ log (β/4*exp (d*log 2/ρ^j))^2)
    (pow_pos hρ j).le))

theorem path {k : ℕ} {N : ℕ → ℕ} (hb : 0 < β) (hd : 0 < d)
    (hρ : 0 < ρ) (hu : ρ < 1) (hn : ∀ j < k, 2 ≤ N j)
    (hstep : ∀ j, j + 1 < k → (N j : ℝ) ≤ (N (j+1) : ℝ)^ρ) :
    (∑ j ∈ Finset.range k, √(2 * D (β/4 * (N j : ℝ)^d))) ≤ ∑' j, term β d ρ j := by
  have ht := summable hb hd hρ hu
  refine le_trans ?_ (ht.sum_le_tsum (Finset.range k) (fun _ _ => sqrt_nonneg _))
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hp : (0 : ℝ) < N j := by
    exact_mod_cast (show 0 < N j by have := hn j hj'; omega)
  unfold term
  refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left (D_antitone (by positivity) ?_)
    (by norm_num))
  rw [rpow_def_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, mul_div_assoc, mul_comm (log (N j))]
  exact mul_le_mul_of_nonneg_left (log_path hρ hn hstep j hj') hd.le

def delta (σ : ℝ) := (1-σ)/2
def ratio (σ : ℝ) := 1-delta σ/2
def series (β σ : ℝ) := ∑' j, term β (delta σ) (ratio σ) j

theorem interval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℕ → ℝ} {L n s : ℕ}
    (hm : ∀ i < L, Measurable (fun ω => X ω i))
    (hx : ∀ ω i, i < L → |X ω i| = 1) (hp : PairBound μ X β σ L)
    (hb : 0 < β) (hσ : 0 ≤ σ) (hu : σ < 1) (hn : 0 < n) (he : s+n ≤ L) :
    deficit μ X s n ≤ series β σ := by
  have hd : 0 < delta σ := by unfold delta; linarith
  have hd' : delta σ ≤ 1 := by unfold delta; linarith
  have hs : 2 * delta σ = 1-σ := by unfold delta; ring
  obtain ⟨k,N,hsize,hstep,_,hcost⟩ := extract_path hm hx hp hb hd hd' hs hσ hn he
  exact hcost.trans (path hb hd (by unfold ratio; linarith : 0 < ratio σ)
    (by unfold ratio; linarith) hsize (fun j hj =>
      (child_bounds (hsize _ hj) hd hd' (hstep j hj)).2.2))

theorem majorant (hb : 0 < β) (hB : 32 ≤ log (β/4)) (hσ : 0 ≤ σ) (hu : σ < 1) :
    series β σ ≤ √50 * (log (β/4)*delta σ*log 2)^(-(1/8:ℝ)) /
      (1 - (ratio σ)^(1/8:ℝ)) := by
  have hd : 0 < delta σ := by unfold delta; linarith
  have hr : 0 < ratio σ := by unfold ratio delta; linarith
  have hr' : ratio σ < 1 := by unfold ratio; linarith
  have hlog : 0 < log (β/4) := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have he (x : ℝ) (hx : 0 ≤ x) : eighth x = x^(1/8:ℝ) := by
    unfold eighth
    simp only [sqrt_eq_rpow]
    rw [← rpow_mul hx, ← rpow_mul hx]
    norm_num
  refine (Scales.series hb hB hd hr hr').2.trans_eq ?_
  rw [bound, ← mul_assoc, he _ (by positivity), he _ hr.le, rpow_neg (by positivity),
    div_eq_mul_inv (√50)]

end
end QuantitativeChain
