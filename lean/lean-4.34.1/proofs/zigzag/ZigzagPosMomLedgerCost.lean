module

public import ZigzagPosMomLedger
public import ZigzagSparseEdgeCharge
@[expose] public section

/-! A deterministic envelope for the field, incidence and star errors. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
open Hazard
variable {n c b k l f : ℕ} {V W : Block n} {P Q : Finset (Block n)}
  {Z : Finset (Label n (c+1))} {Y : Finset (Label n b)} {G : Graph n}
  {E F : ER.Edges n} {t u : EdgeField n} {η M : ℝ}

theorem unit_eq (c : ℕ) : unitCap (c+1) = starUnit c := by
  rw [unitCap,starUnit,pow_succ];field_simp

theorem fair_cap (c : ℕ) : fair (c+1) ≤ unitCap (c+1) := by
  rw [unit_eq,fair,starUnit]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  omega

theorem κ_bound (h : Conditions n b η) : Uniform.intensity n b ≤ coef n b :=
  kappa_upper h.fits (by have := h.large;omega)

theorem κ_nn (n b : ℕ) : 0 ≤ Uniform.intensity n b := by unfold Uniform.intensity expected;positivity

theorem field_cap (s : Small t (driftCap n))
    (hh : ((E ∪ Zigzag.holes Y).card:ℝ) ≤ holeCap n b) :
    fieldError Y E t ≤ fieldCap n b := by
  unfold fieldError fieldCap
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · have p : ((ER.pairs n \ (E ∪ Zigzag.holes Y)).card:ℝ) ≤ (n:ℝ)^2 :=
      (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ((pair_count_upper n).trans
        (half_le_self (sq_nonneg _)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right p (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (s.nn i) (s.lim i) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => (div_le_self (sq_nonneg _) (by norm_num)).trans
    (pow_le_pow_left₀ (s.nn i) (s.lim i) _)

theorem principal_cap (h : Conditions n (c+1) η)
    (f : (F.card:ℝ) ≤ forcedCap n (c+1)) (r : rowsCost Z F ≤ 2*costLimit n) :
    principal Z F (driftCap n) ≤ principalCap n (c+1) := by
  have nn : 0 ≤ driftCap n := by unfold driftCap;positivity
  have fc := fair_cap c
  have u := κ_bound h
  have bb : ((c+1).choose 2:ℝ) ≤ ((c+1:ℕ):ℝ)^2 := by exact_mod_cast Nat.choose_le_pow (c+1) 2
  unfold principal principalCap
  refine add_le_add ?_ (by linarith only [r])
  exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right bb nn)
    (mul_le_mul_of_nonneg_left fc (by norm_num)))
    (mul_le_mul f u (κ_nn _ _) ((Nat.cast_nonneg _).trans f))
    (mul_nonneg (Nat.cast_nonneg _) (κ_nn _ _)) (by unfold unitCap;positivity)

set_option maxHeartbeats 750000 in
theorem star_cap {U : Finset (Block n)} (p : U.card ≤ 2*n)
    (diff : (k:ℝ)-U.card ≤ 2*(n:ℝ)^(0.4:ℝ)+M)
    (hh : ((F ∪ Zigzag.holes Z).card:ℝ) ≤ holeCap n (c+1))
    (d : dirt Z ≤ (n:ℝ)^(0.7:ℝ)) :
    starResidual Z U F (driftCap n) k ≤ starCap n (c+1) M := by
  have uc : (U.card:ℝ) ≤ 2*n := by exact_mod_cast p
  have cc : (c:ℝ) ≤ ((c+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ c
  have dc : 0 ≤ dirt Z := sum_nonneg fun _ _ => dirty_nn _ _
  have bb : (((c+1).choose 2*4:ℕ):ℝ) ≤ ((c+1:ℕ):ℝ)^2*4 := by
    exact_mod_cast Nat.mul_le_mul_right 4 (Nat.choose_le_pow (c+1) 2)
  have un : 0 ≤ starUnit c := by unfold starUnit;positivity
  have dn : 0 ≤ driftCap n := by unfold driftCap;positivity
  have ep : 0 ≤ expected n (c+1) := by unfold expected;positivity
  rw [starResidual,starCap,unit_eq,show 4/(2:ℝ)^c = 4*starUnit c by rw [starUnit];ring]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right diff (by positivity))
      (mul_le_mul uc cc (by positivity) (by positivity)))
      (mul_le_mul_of_nonneg_right hh (by norm_num))) un
  · gcongr
  · gcongr

#print axioms star_cap

end Response.Zigzag.Replica.FibreRepair.Transition
