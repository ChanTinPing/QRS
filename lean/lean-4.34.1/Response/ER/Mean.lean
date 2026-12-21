module

public import Response.ER.Occupancy
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

def wild (P : Law) := ∫ u, (u:ℝ) ∂P.toMeasure
def missOne (k : ℕ) (P : Law) := 1 - (1-wild P)/k

theorem expected_product (k j : ℕ) (P : Law) :
    (∫ u, avoiding k 1 (inputs u) ∂listLaw P j) = (missOne k P) ^ j := by
  have hf : Integrable (fun u : UnitInterval => (u:ℝ)) P.toMeasure :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ u, 1 - (1-(u:ℝ))/k ∂P.toMeasure) = missOne k P := by
    have hi : Integrable (fun u : UnitInterval => (1-u.val)/(k:ℝ)) P.toMeasure :=
      ((integrable_const (1:ℝ)).sub hf).div_const _
    rw [integral_sub (integrable_const (1:ℝ)) hi,
      integral_div, integral_sub (integrable_const (1:ℝ)) hf]
    simp [missOne,wild]
  simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    Nat.cast_one,one_mul,listLaw]
  rw [integral_fin_nat_prod_eq_prod (fun _ (u : UnitInterval) => 1 - (1-u.val)/(k:ℝ))]
  simp [e]

theorem conditional_mean (hk : 2 ≤ k) (P : Law) (j : ℕ) :
    (∫ u, (message hk u).val ∂(listLaw P j)) ≤ ((k:ℝ)-1) * (missOne k P) ^ j := by
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
  have h₁ : Continuous (fun u : Fin j → UnitInterval => (message hk u).val) :=
    continuous_subtypeVal.comp (continuous_message hk j)
  have h₂ : Continuous (fun u : Fin j → UnitInterval => (k-1:ℝ) * avoiding k 1 (inputs u)) := by
    simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    apply continuous_const.mul
    refine continuous_finsetProd
      (f := fun x (u : Fin j → UnitInterval) =>
        1 - ((1 : ℕ) : ℝ) * (1 - (u x : ℝ)) / k)
      (Finset.univ : Finset (Fin j)) ?_
    intro i _
    fun_prop
  rw [← expected_product,← integral_const_mul]
  exact integral_mono (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u => beta_upper hk _ (inputs_mem u))

theorem poisson_pgf (d x : ℝ) :
    HasSum (fun j => poissonMass d j * x^j) (exp (d*(x-1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (d*x)).mul_left (exp (-d))
  rw [← Real.exp_eq_exp_ℝ,← exp_add, show -d+d*x=d*(x-1) by ring] at h
  exact h.congr_fun fun j => by unfold poissonMass; rw [mul_pow]; ring

theorem mean_upper (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law) :
    wild (transform hk hd P) ≤ ((k:ℝ)-1) * exp (-d*(1-wild P)/k) := by
  have h₁ := mean_transform hk hd P (show Continuous (fun x : UnitInterval => x.val) from continuous_subtypeVal)
  have h₂ := (poisson_pgf d (missOne k P)).mul_left ((k:ℝ)-1)
  rw [show -d*(1-wild P)/k = d*(missOne k P-1) by unfold missOne; ring]
  unfold wild
  rw [← h₁.tsum_eq,← h₂.tsum_eq]
  apply h₁.summable.tsum_le_tsum _ h₂.summable
  intro j
  rw [mul_left_comm ((k:ℝ)-1)]
  exact mul_le_mul_of_nonneg_left (conditional_mean hk P j) (mass_nonneg hd _)

theorem invariant (hk : 2 ≤ k) (hd : 0 ≤ d) {r : ℝ}
    (hr : ((k:ℝ)-1) * exp (-d*(1-r)/k) ≤ r) {P : Law} (hP : wild P ≤ r) :
    wild (transform hk hd P) ≤ r := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine (mean_upper hk hd P).trans (le_trans ?_ hr)
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (sub_le_sub_left hP _) (neg_nonpos.mpr hd))
    (Nat.cast_nonneg k))
end Response.ER
