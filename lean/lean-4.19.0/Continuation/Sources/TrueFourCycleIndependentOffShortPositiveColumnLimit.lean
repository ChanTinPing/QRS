module

public import TrueFourCycleIndependentOffShortPositiveInfiniteTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset
open scoped BigOperators Topology
noncomputable section

/-- Sum the column across original roots before applying the infinite
clock bound.  Entry evaluation of the actual exponential supplies
hLimit, with no probabilistic independence input. -/
theorem off_short_positive_column_limit {ι : Type*} [Fintype ι]
    (A : ℕ→ι→ℝ) (E : ι→ℝ) (J : ℕ) (x : ℝ) (hx : 0≤x)
    (hLimit : ∀ i, Tendsto (fun n : ℕ=>∑ k∈range n,A k i) atTop (𝓝 (E i)))
    (hColumn : ∀ k, ∑ i,|A k i| ≤ x^k/(k.factorial:ℝ)) :
    ∑ i, |E i - ∑ k∈range J,A k i| ≤ (2:ℝ)⁻¹^J*Real.exp (2*x) := by
  classical
  have hLim : Tendsto (fun n : ℕ=>∑ i, |(∑ k∈range n,A k i)-(∑ k∈range J,A k i)|)
      atTop (𝓝 (∑ i,|E i-∑ k∈range J,A k i|)) := by
    exact tendsto_finset_sum _ (fun i _=>(hLimit i).sub tendsto_const_nhds |>.abs)
  apply le_of_tendsto hLim
  filter_upwards [eventually_ge_atTop J] with n hn
  have hDiff (i : ι) :
      (∑ k∈range n,A k i)-(∑ k∈range J,A k i)=
        ∑ k∈(range n).filter (fun k=>J≤k),A k i := by
    rw [Finset.sum_filter]
    simp only [←Finset.sum_sub_distrib, show (∑ k∈range J,A k i)=
        ∑ k∈range n,if k<J then A k i else 0 from by
      rw [←Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter,Finset.mem_range]
      omega]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : J≤k
    · simp [hk,not_lt.mpr hk]
    · simp [hk,Nat.lt_of_not_ge hk]
  simp_rw [hDiff]
  calc
    _ ≤ ∑ i, ∑ k∈(range n).filter (fun k=>J≤k), |A k i| :=
      Finset.sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ k∈(range n).filter (fun k=>J≤k), ∑ i, |A k i| := Finset.sum_comm
    _ ≤ ∑ k∈(range n).filter (fun k=>J≤k),x^k/(k.factorial:ℝ) :=
      Finset.sum_le_sum (fun k _=>hColumn k)
    _ ≤ _ := (off_fresh_short_trunk_tail_finite J n x hx).trans
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (show 0≤2*x by positivity) n)
        (by positivity))

end
end JSP960.TrueFourCycle
