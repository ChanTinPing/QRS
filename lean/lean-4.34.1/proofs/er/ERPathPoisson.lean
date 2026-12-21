module

public import ERPathCharge
public import Response.ERLower.IsolatedSoft
public import Response.ERLower.PoissonMissing
@[expose] public section

/-! Removing a further ordered port converts the excess distribution
to the Poisson law of the independent exterior with only the cutoff
normalization. The two-colour payment is uniform in the prior. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Real MeasureTheory Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ}

def outsideCost (k : ℕ) (P : ER.Law) (j : ℕ) :=
  ∫ u, avoiding k 2 (inputs u) / ER.Z k (inputs u) ∂listLaw P j

theorem outside_nonneg (hk : 2 ≤ k) (P : ER.Law) (j : ℕ) : 0 ≤ outsideCost k P j :=
  integral_nonneg fun u => div_nonneg
    (avoiding_bounds hk _ (inputs_mem u)).2.1 (z_pos hk u).le

theorem outside_sum (hd : 0 < d) (hk : 2 ≤ k) (P : ER.Law) :
    HasSum (fun j => poissonMass d j * outsideCost k P j) (pairAbsence k d P) := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  rw [← poissonMissing_pair hk hd.le P ne]
  refine (poissonMissing_read hk hd.le P (presentPair a b)).congr_fun fun j => ?_
  unfold outsideCost
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have eq : presentPair a b = missed ({a,b} : ER.State k) := by funext t; simp [presentPair,ne]
  rw [eq]
  exact (conditionalMissing_pair hk _ _ ne).symm

theorem shifted_pay (hd : 0 < d) (cut : 1/2 ≤ normalizer d l)
    (f : ℕ → ℝ) (nn : ∀ j, 0 ≤ f j) {v : ℝ}
    (sum : HasSum (fun j => poissonMass d j * f j) v) :
    avg (tag hd l) (fun j => (j.val:ℝ) * f (j.val-1)) ≤ 2*d*v := by
  have exact' : avg (tag hd l) (fun j => (j.val:ℝ) * f (j.val-1)) =
      d * (∑ j ∈ range l, poissonMass d j * f j) / normalizer d l := by
    let g (j : ℕ) := poissonMass d j / normalizer d l * (j * f (j-1))
    change (∑ j : Z l, g j.val) = _
    rw [Fin.sum_univ_eq_sum_range,sum_range_succ',show g 0 = 0 by simp [g],add_zero,
      mul_sum,sum_div]
    refine sum_congr rfl fun j _ => ?_
    have e : poissonMass d (j+1) * ((j:ℝ)+1) = d * poissonMass d j := by
      simp only [poissonMass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      field_simp
    simp only [g,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    rw [div_mul_eq_mul_div,← mul_assoc,e,mul_assoc]
  have low := sum.summable.sum_le_tsum (range l) (fun j _ => mul_nonneg (mass_nonneg hd.le _) (nn _))
  rw [sum.tsum_eq] at low
  have nv : 0 ≤ v := by rw [← sum.tsum_eq]; exact tsum_nonneg fun j => mul_nonneg (mass_nonneg hd.le _) (nn _)
  rw [exact',div_le_iff₀ (normalizer_pos hd l)]
  exact (mul_le_mul_of_nonneg_left low hd.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left cut (mul_nonneg hd.le nv)])

theorem shifted_outside (hd : 0 < d) (cut : 1/2 ≤ normalizer d l)
    (win : SoftWindow ((k:ℝ)-1) d) {P : ER.Law} (small : wild P ≤ 1/((k:ℝ)-1)) :
    avg (tag hd l) (fun j => (j.val:ℝ) * outsideCost k P (j.val-1)) ≤
      6*d/((k:ℝ)-1)^3 := by
  have hk : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith [win.size])
  refine (shifted_pay hd cut _ (outside_nonneg hk P) (outside_sum hd hk P)).trans ?_
  refine (mul_le_mul_of_nonneg_left (soft_readouts win small).2 (by positivity)).trans_eq ?_
  ring

theorem subcritical (win : SoftWindow ((k:ℝ)-1) d) :
    6*k*(24*d/((k:ℝ)-1)^3) < 1 := by
  let m := (k:ℝ)-1
  have hm : 1 < m := by unfold m; linarith [win.size]
  have hd := window_small_d win
  have small : d ≤ 0.000001 * m^2 :=
    (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < m))).mp hd.2
  have le : (k:ℝ) ≤ 2*m := by unfold m at *; linarith
  change 6*(k:ℝ)*(24*d/m^3) < 1
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (by linarith : 0 < m) _)]
  linarith only [mul_le_mul_of_nonneg_right le hd.1,
    mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ m),
    pow_pos (by linarith : 0 < m) 3]

#print axioms shifted_outside
#print axioms subcritical
end Response.ERLower.Macro
