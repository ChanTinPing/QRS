module

public import Response.Regular.Projection
@[expose] public section

open Filter Real
noncomputable section
namespace Response.Regular

def firstN (r : ℕ → ℝ) (m : ℕ) (i : Fin m) := r i

theorem var_limit {r a : ℕ → ℝ} {V : ℝ}
    (sum : HasSum (fun i => r i * (a i-1)^2) V) :
    Tendsto (fun m => exp (varCost (firstN r m) (firstN a m))) atTop (nhds (exp V)) := by
  refine ((Real.continuous_exp.tendsto V).comp sum.tendsto_sum_nat).congr fun m => ?_
  simp [Function.comp_apply,← Fin.sum_univ_eq_sum_range,varCost,firstN]

theorem inv_bound {r a : ℕ → ℝ} {V κ : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hk : 0 < κ) (ha : ∀ i, κ ≤ a i)
    (sum : HasSum (fun i => r i * (a i-1)^2) V) (m : ℕ) :
    exp (invCost (firstN r m) (firstN a m)) ≤ exp (V/κ) := by
  apply exp_le_exp.mpr
  have aux : (∑ i ∈ Finset.range m, r i * (a i-1)^2) ≤ V :=
    ge_of_tendsto sum.tendsto_sum_nat (by
      filter_upwards [eventually_ge_atTop m] with n hn
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (fun i _ _ => mul_nonneg (hr _) (sq_nonneg _)))
  rw [← Fin.sum_univ_eq_sum_range] at aux
  refine le_trans ?_ (div_le_div_of_nonneg_right aux hk.le)
  simp only [div_eq_mul_inv, Finset.sum_mul]
  unfold invCost
  simp only [div_eq_mul_inv]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (by simpa [firstN] using one_div_le_one_div_of_le hk (ha i))
    (mul_nonneg (hr i) (sq_nonneg _))

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {l : Filter ℕ}

/-- Small-subgraph conditioning on the simple-graph law. The coordinates
are cycle lengths 3,4,..., so every limiting likelihood ratio is positive.
Requires only point probabilities, weighted point masses and an upper
bound for the second moment of the normalized count. -/
theorem simple_conditioning (w Y : (n : ℕ) → Ω n → ℝ)
    (X : (m n : ℕ) → Ω n → Fin m → ℕ)
    (hw : ∀ n ω, 0 ≤ w n ω) (norm : ∀ᶠ n in l, ∑ ω, w n ω = 1)
    {r a : ℕ → ℝ} {V κ : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hk : 0 < κ) (ha : ∀ i, κ ≤ a i)
    (sum : HasSum (fun i => r i * (a i-1)^2) V)
    (base : ∀ m x, Tendsto (fun n => cell (w n) (X m n) x) l
      (nhds (atom (firstN r m) x)))
    (bias : ∀ m x, Tendsto (fun n => biased (w n) (Y n) (X m n) x) l
      (nhds (atom (fun i => firstN r m i*firstN a m i) x)))
    (upper : ∀ u > exp V, ∀ᶠ n in l, second (w n) (Y n) < u) :
    Tendsto (fun n => zeroProb (w n) (Y n)) l (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    exact Eventually.of_forall fun n => lt_of_lt_of_le hu
      (Finset.sum_nonneg fun ω _ => mul_nonneg (hw _ _) (by split <;> norm_num))
  intro ε he
  let t := ε / (2*exp (V/κ))
  have ht : 0 < t := by unfold t; positivity
  have small : t^3 * exp (V/κ) < t^2 * ε := by
    have teq : t * exp (V/κ) = ε/2 := by unfold t; field_simp
    rw [pow_succ, mul_assoc, teq]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have gt : exp V - t^2*ε + t^3 * exp (V/κ) < exp V := by linarith
  obtain ⟨m,hm⟩ := ((var_limit sum).eventually (lt_mem_nhds gt)).exists
  let R := firstN r m
  let A := firstN a m
  have hA (i : Fin m) : 0 < A i := hk.trans_le (ha i)
  have inv := mul_le_mul_of_nonneg_left (inv_bound hr hk ha sum m) (pow_nonneg ht.le 3)
  have gl : exp V + t^2 - t^2*ε < exp (varCost R A) + t^2*1 - t^3*exp (invCost R A) := by
    change exp V - t^2*ε + t^3 * exp (V/κ) < exp (varCost R A) at hm
    change t^3*exp (invCost R A) ≤ _ at inv
    linarith [sq_nonneg t]
  obtain ⟨b,hb⟩ := ((box_credit R A hA t).eventually (lt_mem_nhds gl)).exists
  let S := box (Fin m) b
  let L := tiltWord R A
  let C := ∑ x ∈ S, credit t (L x) (atom R x) (atom (fun i => R i*A i) x)
  change exp V + t^2 - t^2*ε < C at hb
  let P := fun n => ∑ x ∈ S, credit t (L x) (cell (w n) (X m n) x)
    (biased (w n) (Y n) (X m n) x)
  have lim : Tendsto P l (nhds C) := by
    unfold P C
    refine tendsto_finsetSum S fun x _ => ?_
    exact ((bias m x).const_mul _).add ((base m x).const_mul _)
  obtain ⟨u,hu,hu'⟩ := exists_between hb
  filter_upwards [norm, lim.eventually (lt_mem_nhds hu'),
    upper (u - t^2 + t^2*ε) (by linarith)] with n hn hp hy
  change u < P n at hp
  have h := projection (w n) (Y n) (X m n) (hw n) hn S L (tilt_positive R A hA) ht
  change t^2 * zeroProb (w n) (Y n) + P n ≤ _ at h
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  linarith only [hp,hy,h]

end Response.Regular
