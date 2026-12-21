module

public import Response.ER.Middle
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.ER
variable {k j : ℕ}

theorem inclusion_bad (hk : 2 ≤ k) (us : List ℝ) :
    1-Z k us = ∑ r ∈ range (k+1), (-1:ℝ)^r * k.choose r * avoiding k r us := by
  rw [inclusion_exclusion hk,sum_range_succ']
  have eq : (∑ r ∈ range k, (-1:ℝ)^(r+1) * k.choose (r+1) * avoiding k (r+1) us)
      = -acgVertex k us := by
    unfold acgVertex
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro r _
    rw [pow_succ];ring
  rw [eq]
  simp [avoiding];ring

theorem expected_avoid (k r j : ℕ) (P : Law) :
    (∫ u, avoiding k r (inputs u) ∂listLaw P j) =
      (1-r*(1-wild P)/(k:ℝ))^j := by
  have e : (∫ u, 1-r*(1-(u:ℝ))/(k:ℝ) ∂P.toMeasure) = 1-r*(1-wild P)/(k:ℝ) := by
    have hf : Integrable (fun u : UnitInterval => (u:ℝ)) P.toMeasure :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi : Integrable (fun u : UnitInterval => r*(1-u.val)/(k:ℝ)) P.toMeasure :=
      (((integrable_const (1:ℝ)).sub hf).const_mul (r:ℝ)).div_const _
    rw [integral_sub (integrable_const (1:ℝ)) hi,integral_div,integral_const_mul,
      integral_sub (integrable_const (1:ℝ)) hf]
    simp [wild]
  simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply,listLaw]
  rw [integral_fin_nat_prod_eq_prod (fun _ (u : UnitInterval) => 1-r*(1-u.val)/(k:ℝ))]
  simp [e]

theorem invalid_average (hk : 2 ≤ k) (P : Law) (j : ℕ) :
    (∫ u, 1-Z k (inputs u) ∂listLaw P j) =
      ∑ r ∈ range (k+1), (-1:ℝ)^r * k.choose r * (1-r*(1-wild P)/(k:ℝ))^j := by
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw;infer_instance
  have hi (r : ℕ) : Integrable
      (fun u => (-1:ℝ)^r * k.choose r * avoiding k r (inputs u)) (listLaw P j) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    apply continuous_const.mul
    refine continuous_finsetProd
      (f := fun x (u : Fin j → UnitInterval) =>
        1 - ((r : ℕ) : ℝ) * (1 - (u x : ℝ)) / k)
      (Finset.univ : Finset (Fin j)) ?_
    intro _ _
    fun_prop
  simp_rw [inclusion_bad hk]
  rw [integral_finsetSum _ (fun r _ => hi r)]
  simp_rw [integral_const_mul,expected_avoid]

/-- Exponential tilting of the number of incoming letters. -/
theorem tilt (hk : 2 ≤ k) (P : Law) (d a : ℝ) :
    HasSum (fun j => poissonMass d j * a^j * ∫ u, 1-Z k (inputs u) ∂listLaw P j)
      (exp (d*(a-1)) * (1 - exp (-d*a*(1-wild P)/k))^k) := by
  let z := exp (-d*a*(1-wild P)/k)
  let b := fun r : ℕ => 1-r*(1-wild P)/(k:ℝ)
  have hs (r : ℕ) : HasSum
      (fun j => poissonMass d j * a^j * ((-1:ℝ)^r * k.choose r * b r ^ j))
      (exp (d*(a-1)) * ((-z)^r * (1:ℝ)^(k-r) * k.choose r)) := by
    have he : exp (d*(a*b r-1)) = exp (d*(a-1))*z^r := by
      unfold z b
      rw [← exp_natCast_mul,← exp_add];congr 1;ring
    have h := (poisson_pgf d (a*b r)).mul_left ((-1:ℝ)^r * k.choose r)
    rw [he] at h
    rw [show exp (d*(a-1)) * ((-z)^r * (1:ℝ)^(k-r) * k.choose r) =
        (-1:ℝ)^r * k.choose r * (exp (d*(a-1))*z^r) by rw [neg_pow];ring]
    apply h.congr_fun
    intro j
    rw [mul_pow]
    ring
  change HasSum _ (exp (d*(a-1)) * (1-z)^k)
  rw [show 1-z = -z+1 by ring, add_pow, mul_sum]
  apply (hasSum_sum (s := range (k+1)) (fun r _ => hs r)).congr_fun
  intro j
  rw [invalid_average hk, mul_sum]
end Response.ER
