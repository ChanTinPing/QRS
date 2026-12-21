module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

/-! The ordered hazard calculation for tagged avoidance. This estimates
the change-of-measure ratio by two neighbor-union bounds and then
accumulates the resulting covariance corrections in the logarithm. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

/-- `u` and `v` are the neighbor union probabilities without and with
forcing the current event. The first-order union bounds are `a` and `b`. -/
theorem tagHazard_ratio_error {a b u v : ℝ}
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : v ≤ b) (small : a ≤ 1/2) :
    |(1-v)/(1-u) - (1+a-b)| ≤ 2*((a-u)+(b-v)+u*|a-b|) := by
  have pos : 0 < 1-u := by linarith
  have eq : (1-v)/(1-u) - (1+a-b) = (-(a-u)+(b-v)+u*(a-b))/(1-u) := by
    field_simp [pos.ne']
    ring
  rw [eq,abs_div,abs_of_nonneg pos.le]
  have err : |-(a-u)+(b-v)+u*(a-b)| ≤ (a-u)+(b-v)+u*|a-b| := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg hu]
    apply add_le_add _ le_rfl
    exact (abs_add_le ..).trans_eq (by rw [abs_neg,abs_of_nonneg (sub_nonneg.mpr ha),
      abs_of_nonneg (sub_nonneg.mpr hb)])
  refine (div_le_div_of_nonneg_right err pos.le).trans ((div_le_iff₀ pos).mpr ?_)
  have h : 0 ≤ (a-u)+(b-v)+u*|a-b| := by positivity [sub_nonneg.mpr ha,sub_nonneg.mpr hb]
  have h' : 0 ≤ 1-2*u := by linarith
  nlinarith only [mul_nonneg h h']

/-- Add the replacement of the conditional neighbor sums by their
unconditional values. `p*(b₀-a₀)` is the ordered covariance term. -/
theorem tagHazard_covariance_error {a b u v a₀ b₀ p : ℝ} (hp : 0 ≤ p)
    (hu : 0 ≤ u) (ha : u ≤ a) (hb : v ≤ b) (small : a ≤ 1/2) :
    |p*((1-v)/(1-u)) - (p-p*(b₀-a₀))| ≤
      p*(2*((a-u)+(b-v)+u*|a-b|)+|a-a₀|+|b-b₀|) := by
  have eq : p*((1-v)/(1-u)) - (p-p*(b₀-a₀)) =
      p*(((1-v)/(1-u)-(1+a-b))+(a-a₀)-(b-b₀)) := by ring
  rw [eq,abs_mul,abs_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [sub_eq_add_neg]
  refine (abs_add_le ..).trans (add_le_add ?_ (abs_neg _).le)
  exact (abs_add_le ..).trans (add_le_add (tagHazard_ratio_error hu ha hb small) le_rfl)

theorem log_hazard_error {h : ℝ} (nn : 0 ≤ h) (small : h ≤ 1/2) :
    |log (1-h)+h| ≤ 2*h^2 := by
  have hh : |h| < 1 := by rw [abs_of_nonneg nn]; linarith
  have err := abs_log_sub_add_sum_range_le hh 1
  simp only [sum_range_one,zero_add,pow_one,Nat.cast_zero,div_one,abs_of_nonneg nn] at err
  norm_num at err
  rw [add_comm]
  refine err.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  nlinarith only [mul_nonneg (sq_nonneg h) (show 0 ≤ 1-2*h by linarith)]

/-- The logarithmic remainder in the ordered second-order avoidance
calculation, with a separate error for each hazard. -/
theorem log_tagged_avoidance_error {I : Type*} (T : Finset I) (h p covariance err : I → ℝ)
    (hn : ∀ i ∈ T, 0 ≤ h i) (hs : ∀ i ∈ T, h i ≤ 1/2) (hp : ∀ i ∈ T, h i ≤ p i)
    (herror : ∀ i ∈ T, |h i-(p i-covariance i)| ≤ err i) :
    |log (∏ i ∈ T, (1-h i)) + (∑ i ∈ T, p i) - ∑ i ∈ T, covariance i| ≤
      ∑ i ∈ T, (err i + 2*(p i)^2) := by
  rw [log_prod (fun i hi => (show (0:ℝ) < 1-h i by linarith [hs i hi]).ne'), ← sum_add_distrib,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [show log (1-h i)+p i-covariance i = (log (1-h i)+h i) - (h i-(p i-covariance i)) by ring,
    sub_eq_add_neg, add_comm (err i)]
  refine (abs_add_le ..).trans (add_le_add ?_ ((abs_neg _).le.trans (herror i hi)))
  exact (log_hazard_error (hn i hi) (hs i hi)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hn i hi) (hp i hi) _) (by norm_num))

/-- A product of ordered hazards with the neighbor probabilities held
separate from their unconditional approximations. The hypotheses on
the two unions are the directly applicable Bonferroni and Harris bounds. -/
theorem ordered_tag_log_avoidance {I : Type*} (T : Finset I) (p u v a b a₀ b₀ : I → ℝ)
    (hp : ∀ i ∈ T, 0 ≤ p i ∧ p i ≤ 1/2)
    (hn : ∀ i ∈ T, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1)
    (hfirst : ∀ i ∈ T, u i ≤ a i ∧ a i ≤ 1/2 ∧ v i ≤ b i) :
    |log (∏ i ∈ T, (1-p i*((1-v i)/(1-u i)))) + (∑ i ∈ T, p i) -
        ∑ i ∈ T, p i*(b₀ i-a₀ i)| ≤
      ∑ i ∈ T, (p i*(2*((a i-u i)+(b i-v i)+u i*|a i-b i|)+|a i-a₀ i|+|b i-b₀ i|) + 2*(p i)^2) := by
  have pos (i : I) (hi : i ∈ T) : 0 < 1-u i := by
    linarith [(hfirst i hi).1,(hfirst i hi).2.1]
  have hle (i : I) (hi : i ∈ T) : p i*((1-v i)/(1-u i)) ≤ p i :=
    mul_le_of_le_one_right (hp i hi).1 ((div_le_one (pos i hi)).mpr (by linarith [(hn i hi).2.1]))
  refine log_tagged_avoidance_error T _ p _ _ (fun i hi => ?_)
    (fun i hi => (hle i hi).trans (hp i hi).2) hle (fun i hi => ?_)
  · exact mul_nonneg (hp i hi).1 (div_nonneg (by linarith [(hn i hi).2.2]) (pos i hi).le)
  · exact tagHazard_covariance_error (hp i hi).1 (hn i hi).1 (hfirst i hi).1 (hfirst i hi).2.2 (hfirst i hi).2.1

end Response.Zigzag.Replica.FibreRepair
