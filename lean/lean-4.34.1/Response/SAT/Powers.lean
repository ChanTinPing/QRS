module

public import Response.SAT.Positive
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
theorem mono_cont (s t : ℕ) : Continuous (mono s t) := by unfold mono; fun_prop

theorem mult_mixed (μ ν : ChannelLaw) (s t : ℕ) :
    mixed (pushPair mult_cont μ ν) s t = mixed μ s t * mixed ν s t := by
  have he : (pushPair mult_cont μ ν).toMeasure = (coupled μ ν).map (pairWith mult) := rfl
  unfold mixed
  rw [he,integral_map (pair_cont mult_cont).measurable.aemeasurable
    (mono_cont s t).aestronglyMeasurable]
  have hx (p : Input × Input) :
      mono s t (pairWith mult p) = mono s t p.1 * mono s t p.2 := by
    simp only [mono,pairWith,mult,mul_pow]
    ring
  simp only [hx,coupled]
  exact integral_prod_mul _ _

theorem branch_mixed (μ : ChannelLaw) (s t n : ℕ) :
    mixed (branch μ n) s t = (mixed (pushPair avoid_cont μ μ) s t)^n := by
  induction n with
  | zero => simp [mixed,branch,fullValue,mono]
  | succ n ih => rw [branch,mult_mixed,ih,pow_succ]

theorem arm_mixed {d : ℝ} (hd : 0 ≤ d) (μ : ChannelLaw) (s t : ℕ) :
    mixed (armPair d μ) s t = exp (d*(mixed (pushPair avoid_cont μ μ) s t - 1)) := by
  have h := poisson_sum d (branch μ) (compact_int (mono_cont s t))
  simp only [max_eq_left hd] at h
  apply h.unique
  let a := mixed (pushPair avoid_cont μ μ) s t
  have hs := (NormedSpace.expSeries_div_hasSum_exp (d*a)).mul_left (exp (-d))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -d+d*a=d*(a-1) by ring] at hs
  refine hs.congr_fun fun n => ?_
  change ER.poissonMass d n * mixed (branch μ n) s t =
     exp (-d) * ((d*a)^n/(n.factorial : ℝ))
  rw [branch_mixed,ER.poissonMass,mul_pow]
  dsimp [a]
  ring

theorem mixed_cont (s t : ℕ) : Continuous (fun μ => mixed μ s t) :=
  ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact ⟨_,mono_cont s t⟩)
end Response.SAT
