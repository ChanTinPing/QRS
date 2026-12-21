module

public import Response.ER.Atomic
@[expose] public section
open MeasureTheory Real Finset Filter
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ} {P : Law}

theorem mass_square (hd : 0 ≤ d) :
    HasSum (fun n => poissonMass d n * (n:ℝ)^2) (d*(d+1)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero]
  apply (((mass_mean hd).add (mass_total hd)).mul_left d).congr_fun
  intro n
  rw [Nat.cast_add,Nat.cast_one,sq,← mul_assoc,poisson_shift]
  ring

theorem power_tangent {x a L : ℝ} (hx : 0 < x) (hu : x ≤ 1) (ha : 0 ≤ a)
    (hb : ‖log x‖ ≤ L) : x^a ≤ 1 + a*log x + a^2*L^2 := by
  let t := -(log x * a)
  have ht : 0 ≤ t := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (log_nonpos hx.le hu) ha)
  have he : exp (-t) ≤ 1/(1+t) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp t])
  have h : 1/(1+t) ≤ 1-t+t^2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_nonneg ht 3]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.norm_eq_abs,sq_abs] at hs
  rw [rpow_def_of_pos hx,show log x*a = -t by unfold t; ring]
  apply (he.trans h).trans
  unfold t
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg a)]

theorem power_degree (hk : 2 ≤ k) (A : Atomic P) (j m : ℕ) :
    words A.r A.u j (fun vs => (Z k vs)^(alpha m)) ≤
    1 + alpha m * (∫ u, log (Z k (inputs u)) ∂listLaw P j) +
      (alpha m)^2 * (j * -log (1-1/(k:ℝ)))^2 := by
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw;infer_instance
  let z (u : Fin j → UnitInterval) := Z k (inputs u)
  let L := (alpha m)^2 * (j * -log (1-1/(k:ℝ)))^2
  have hf : Continuous (fun u => (z u)^(alpha m)) :=
    (continuous_Z hk j).rpow_const (fun u => Or.inl (z_pos hk u).ne')
  have hg : Continuous (fun u => log (z u)) :=
    (continuous_Z hk j).log (fun u => (z_pos hk u).ne')
  have hi := (hg.integrable_of_hasCompactSupport (μ := listLaw P j)
    (HasCompactSupport.of_compactSpace _)).const_mul (alpha m)
  rw [← A.word_integral j _ hf]
  apply le_trans (b := ∫ u, 1 + alpha m * log (z u) + L ∂listLaw P j)
  · apply integral_mono (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((integrable_const (1:ℝ)).add hi).add (integrable_const _))
    intro u
    exact power_tangent (z_pos hk u) (bounds hk _ (inputs_mem u)).2.2 (alpha_pos m).le
      (log_bound hk u)
  have ha : Integrable (fun x => 1 + alpha m * log (z x)) (listLaw P j) :=
    (integrable_const _).add hi
  rw [integral_add ha (integrable_const L),
    integral_add (integrable_const _) hi,integral_const_mul]
  simp [z,L]

theorem vertex_tangent (hk : 2 ≤ k) (hd : 0 ≤ d) (A : Atomic P) (m : ℕ) :
    powerMean k m d A.r A.u ≤
      1 + alpha m * vertex k d P + (alpha m)^2 * (d*(d+1)*(-log (1-1/(k:ℝ)))^2) := by
  have hv : HasSum (fun j => poissonMass d j *
      ∫ u, log (Z k (inputs u)) ∂listLaw P j) (vertex k d P) :=
    (summable_vertex hk hd P).hasSum
  have hs := ((mass_total hd).add (hv.mul_left (alpha m))).add
    (((mass_square hd).mul_right ((-log (1-1/(k:ℝ)))^2)).mul_left ((alpha m)^2))
  apply hasSum_le _ (power_sum hk m hd A.total A.pos) hs
  intro j
  apply le_trans (mul_le_mul_of_nonneg_left (power_degree hk A j m) (mass_nonneg hd j))
  exact le_of_eq (by ring)

theorem edge_tangent (hk : 2 ≤ k) (A : Atomic P) (m : ℕ) :
    1 + alpha m * (∫ z, log (q k z.1 z.2) ∂(P.toMeasure.prod P.toMeasure)) ≤
      meanScalar k m A.r A.u := by
  rw [A.edge_integral hk]
  have ht (a b : A.I) : 1 + alpha m * log (q k (A.u a) (A.u b)) ≤
      (q k (A.u a) (A.u b))^(alpha m) := by
    rw [rpow_def_of_pos (q_pos hk _ _),mul_comm,add_comm]
    exact add_one_le_exp _
  have h := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left (ht a b) (A.pos b))) (A.pos a))
  simp only [mul_add,sum_add_distrib,mul_one,A.total] at h
  simp only [meanScalar,mul_sum]
  simpa only [mul_sum,mul_left_comm] using h
end Response.ER
