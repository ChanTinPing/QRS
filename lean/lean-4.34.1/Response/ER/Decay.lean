module

public import Response.ER.Quadratic
@[expose] public section
open Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.ER
variable {k n : ℕ} {d : ℝ} {P : Law}

def rate (k : ℕ) (d : ℝ) (A : Atomic P) (m : ℕ) :=
  powerMean k m d A.r A.u - 1 - d/2*(meanScalar k m A.r A.u-1)

theorem negative_rate (hk : 2 ≤ k) (hd : 0 ≤ d) (A : Atomic P)
    (hn : phi k d P < 0) : ∃ m, rate k d A m < 0 := by
  let c := d*(d+1)*(-log (1-1/(k:ℝ)))^2
  have ht : Tendsto alpha atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨m,hm⟩ := ((ht.mul_const c).eventually
    (gt_mem_nhds (show 0*c < -phi k d P by linarith))).exists
  refine ⟨m,?_⟩
  have he : phi k d P = vertex k d P - d/2 *
      ∫ z, log (q k z.1 z.2) ∂(P.toMeasure.prod P.toMeasure) := rfl
  have hh := mul_lt_mul_of_pos_left hm (alpha_pos m)
  rw [he] at hh
  unfold c at hh
  unfold rate
  linarith only [hh,vertex_tangent hk hd A m,
    mul_le_mul_of_nonneg_left (edge_tangent hk A m) hd]

theorem power_nonneg (hk : 2 ≤ k) (hd : 0 ≤ d) (A : Atomic P) (m : ℕ) :
    0 ≤ powerMean k m d A.r A.u := by
  apply tsum_nonneg
  intro j
  apply mul_nonneg (mass_nonneg hd j)
  exact (words_le A.r A.u A.total A.pos j (fun vs => (Z k vs)^(alpha m)) (fun v =>
    ⟨rpow_nonneg (z_pos hk v).le _,rpow_le_one (z_pos hk v).le
      (bounds hk _ (inputs_mem v)).2.2 (alpha_pos m).le⟩)).1

theorem finite_upper (hk : 2 ≤ k) (hd : 0 ≤ d) (A : Atomic P) (m : ℕ) (hn : 0 < n) :
    colorProb k n d ≤ exp (d/2) * (exp (rate k d A m))^n := by
  let b := meanScalar k m A.r A.u-1
  let a := powerMean k m d A.r A.u
  have hs := survival_bound hk hn hd A.total A.pos A.u m
  have ha : a ≤ exp (a-1) := by linarith [add_one_le_exp (a-1)]
  have he := hs.trans (pow_le_pow_left₀ (power_nonneg hk hd A m) ha n)
  apply le_of_mul_le_mul_left _ (exp_pos (n*d/2*b))
  apply le_of_mul_le_mul_left _ (exp_pos (-(d/2)))
  rw [mul_left_comm]
  apply he.trans
  unfold rate
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← exp_add,← exp_add,← exp_add]
  exact le_of_eq (congrArg exp (by unfold a b; ring))

theorem atomic_decay (hk : 2 ≤ k) (hd : 0 ≤ d) (A : Atomic P) (hn : phi k d P < 0) :
    Tendsto (fun n => colorProb k n d) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := negative_rate hk hd A hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr hm)).const_mul (exp (d/2))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => (prob_bounds k n d).1)
    ((eventually_gt_atTop 0).mono fun _ h => finite_upper hk hd A m h)

end Response.ER
