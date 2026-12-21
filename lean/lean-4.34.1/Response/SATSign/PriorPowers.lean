module

public import Response.SATSign.PoissonMoment
public import Response.SAT.Branch
@[expose] public section

namespace Response.SATSign
open MeasureTheory Finset
open Response.ER (UnitInterval Law)
open Response.SAT (independent priorBranch armPrior pushScalar)

noncomputable def lawMoment (ρ : Law) (j : ℕ) : ℝ :=
  ∫ x, x.val^j ∂ρ.toMeasure

noncomputable def pairMoment (ρ : Law) (j : ℕ) : ℝ :=
  ∫ p, (Response.SAT.stay p)^j ∂independent ρ ρ

theorem pairMoment_formula (ρ : Law) (j : ℕ) :
    pairMoment ρ j = ∑ k ∈ range (j+1), (-1)^k * (j.choose k : ℝ) * (lawMoment ρ k)^2 := by
  unfold pairMoment lawMoment independent Response.SAT.stay
  exact paired_stay_moment ρ.toMeasure Subtype.val continuous_subtypeVal j

theorem priorBranch_power (ρ : Law) (j n : ℕ) :
    lawMoment (priorBranch ρ n) j = (pairMoment ρ j)^n := by
  have ht : Continuous (fun x : UnitInterval => x.val^j) := continuous_subtypeVal.pow _
  induction n with
  | zero => simp [lawMoment,priorBranch,Response.SAT.fullValue]
  | succ n ih =>
    simp only [priorBranch]
    have hm (P Q : Law) :
        lawMoment (pushScalar Response.SAT.mult_cont P Q) j = lawMoment P j * lawMoment Q j := by
      have hm₀ : (pushScalar Response.SAT.mult_cont P Q).toMeasure =
          (independent P Q).map (Function.uncurry Response.SAT.mult) := rfl
      unfold lawMoment
      rw [hm₀, integral_map Response.SAT.mult_cont.measurable.aemeasurable ht.aestronglyMeasurable]
      change (∫ p : UnitInterval × UnitInterval, (p.1.val*p.2.val)^j
          ∂P.toMeasure.prod Q.toMeasure) = _
      simp_rw [mul_pow]
      exact integral_prod_mul (μ := P.toMeasure) (ν := Q.toMeasure)
        (fun x : UnitInterval => x.val^j) (fun x : UnitInterval => x.val^j)
    have ha : lawMoment (pushScalar Response.SAT.avoid_cont ρ ρ) j = pairMoment ρ j := by
      have hm₀ : (pushScalar Response.SAT.avoid_cont ρ ρ).toMeasure =
          (independent ρ ρ).map (Function.uncurry Response.SAT.avoid) := rfl
      unfold lawMoment pairMoment
      rw [hm₀, integral_map Response.SAT.avoid_cont.measurable.aemeasurable ht.aestronglyMeasurable]
      rfl
    rw [hm, ih, ha, pow_succ]

theorem armPrior_power {rate : ℝ} (hrate : 0 ≤ rate) (ρ : Law) (j : ℕ) :
    lawMoment (armPrior rate ρ) j = Real.exp (rate*(pairMoment ρ j - 1)) := by
  have ht : Continuous (fun x : UnitInterval => x.val^j) := continuous_subtypeVal.pow _
  have h := Response.SAT.poisson_sum rate (priorBranch ρ) (Response.SAT.compact_int ht)
  simp only [max_eq_left hrate] at h
  apply h.unique
  let a := pairMoment ρ j
  have hs := (NormedSpace.expSeries_div_hasSum_exp (rate*a)).mul_left (Real.exp (-rate))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -rate+rate*a=rate*(a-1) by ring] at hs
  refine hs.congr_fun fun n => ?_
  change Response.ER.poissonMass rate n * lawMoment (priorBranch ρ n) j =
     Real.exp (-rate) * ((rate*a)^n/(n.factorial : ℝ))
  rw [priorBranch_power, Response.ER.poissonMass, mul_pow]
  dsimp [a]
  ring

end Response.SATSign
