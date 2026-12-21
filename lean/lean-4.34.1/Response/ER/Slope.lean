module

public import Response.ER.Telescope
@[expose] public section

/-! An exact continuous divided difference. Removing one letter before
bounding the change only costs the first Poisson moment. -/
open MeasureTheory Real Finset
open scoped Topology
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

def vertex (k : ℕ) (d : ℝ) (P : Law) :=
  ∑' j, poissonMass d j * logVertex k (fun _ : Fin j => P)

def vertexSlope (hk : 2 ≤ k) (d : ℝ) (P Q : Law) (t : UnitInterval) :=
  ∑' j, poissonMass d (j+1) * delta hk P Q t j

theorem slope_continuous (hk : 2 ≤ k) (hd : 0 ≤ d) (P Q : Law) :
    Continuous (vertexSlope hk d P Q) := by
  have hs := (summable_nat_add_iff 1).mpr (mass_mean hd).summable
  refine continuous_tsum (fun i => continuous_const.mul (delta_cont hk P Q i))
    (hs.mul_right (2 * -log (1-1/(k:ℝ)))) ?_
  intro n t
  rw [norm_mul,norm_eq_abs (poissonMass d _),abs_of_nonneg (mass_nonneg hd _),
    mul_assoc,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (delta_bound hk P Q n t) (mass_nonneg hd _)

theorem vertex_diff (hk : 2 ≤ k) (hd : 0 ≤ d) (P Q : Law) (t : UnitInterval) :
    vertex k d (mix P Q t) - vertex k d P = t.val * vertexSlope hk d P Q t := by
  let term (R : Law) (j : ℕ) := poissonMass d j * logVertex k (fun _ : Fin j => R)
  have hs (R : Law) : HasSum (term R) (vertex k d R) := (summable_vertex hk hd R).hasSum
  have h := (hasSum_nat_add_iff' 1).mpr ((hs (mix P Q t)).sub (hs P))
  have he (R : Law) : term R 0 = 0 := by
    simp [term,logVertex,inputs,Z,eval,live,show k ≠ 0 by omega]
  simp only [sum_range_one, he,sub_zero] at h
  unfold vertexSlope
  rw [← tsum_mul_left]
  refine (HasSum.tsum_eq ?_).symm
  apply h.congr_fun
  intro n
  unfold term
  rw [← mul_sub,telescope hk]
  ring

theorem poisson_shift (d : ℝ) (n : ℕ) :
    poissonMass d (n+1) * ((n:ℝ)+1) = d * poissonMass d n := by
  simp only [poissonMass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem slope_zero (hk : 2 ≤ k) (hd : 0 ≤ d) (P Q : Law) :
    vertexSlope hk d P Q origin =
    d * (energy k (transform hk hd P) P - energy k (transform hk hd P) Q) := by
  have hs (R : Law) : HasSum (fun j => poissonMass d j *
      impact hk (fun _ : Fin j => P) R) (energy k (transform hk hd P) R) := by
    rw [energy_loss hk]
    exact mean_transform hk hd P (loss_cont hk R)
  refine HasSum.tsum_eq ?_
  apply (((hs P).sub (hs Q)).mul_left d).congr_fun
  intro n
  rw [delta_zero,← mul_assoc,poisson_shift]
  ring

def slope (hk : 2 ≤ k) (d : ℝ) (P Q : Law) (t : UnitInterval) :=
  vertexSlope hk d P Q t + d / 2 *
    (2 * (energy k P Q - energy k P P) + t.val * discrepancy k P Q)

theorem full_diff (hk : 2 ≤ k) (hd : 0 ≤ d) (P Q : Law) (t : UnitInterval) :
    phi k d (mix P Q t) - phi k d P = t.val * slope hk d P Q t := by
  have he (R : Law) : phi k d R = vertex k d R + d / 2 * energy k R R := by
    unfold phi energy
    rw [integral_neg,mul_neg,← sub_eq_add_neg]
    rfl
  rw [he,he,energy_mix hk,energy_symm hk P (mix P Q t),energy_symm hk Q (mix P Q t),
    energy_mix hk,energy_mix hk,energy_symm hk Q P]
  unfold slope discrepancy
  linarith only [vertex_diff hk hd P Q t]

theorem fixed_of_segment (hk : 2 ≤ k) (hd : 0 < d) (P : Law)
    (hp : ∀ t, phi k d P ≤ phi k d (mix P (transform hk hd.le P) t)) : P = transform hk hd.le P := by
  let Q := transform hk hd.le P
  have hs : Continuous (slope hk d P Q) :=
    (slope_continuous hk hd.le P Q).add (continuous_const.mul
      (continuous_const.add (continuous_subtypeVal.mul continuous_const)))
  let one : UnitInterval := ⟨1,zero_le_one,le_rfl⟩
  have hh : Set.Ioc origin one ⊆ {t | 0 ≤ slope hk d P Q t} := by
    intro t ht
    have ht' : 0 < t.val := ht.1
    apply nonneg_of_mul_nonneg_right _ ht'
    rw [← full_diff hk hd.le]
    exact sub_nonneg.mpr (hp _)
  have hc := closure_minimal hh (isClosed_le continuous_const hs)
  have h01 : origin ≠ one := by intro h; have e := congrArg Subtype.val h; exact zero_ne_one e
  rw [closure_Ioc h01] at hc
  have h0 : 0 ≤ slope hk d P Q origin := hc (show origin ∈ Set.Icc origin one from
    ⟨le_rfl,show (0:ℝ) ≤ 1 from zero_le_one⟩)
  by_contra h
  have hn : 0 < d * discrepancy k P Q := mul_pos hd (strict_kernel hk h)
  unfold slope at h0
  rw [slope_zero hk hd.le,show origin.val = 0 from rfl,energy_symm hk (transform hk hd.le P) P] at h0
  unfold discrepancy at hn
  unfold Q at hn h0
  linarith

theorem minimizing_fixed (hk : 2 ≤ k) (hd : 0 < d) (P : Law)
    (hp : ∀ Q, phi k d P ≤ phi k d Q) : P = transform hk hd.le P :=
  fixed_of_segment hk hd P fun _ => hp _

theorem optimal_fixed_point_exists (hk : 2 ≤ k) (hd : 0 < d) :
    ∃ P : Law, P = transform hk hd.le P ∧ ∀ Q, phi k d P ≤ phi k d Q := by
  obtain ⟨P,hP⟩ := optimizer_exists hk hd.le
  exact ⟨P,minimizing_fixed hk hd P hP,hP⟩
end Response.ER
