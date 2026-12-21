module

public import Response.SATSign.PriorPowers
public import Response.SATModel.Moments
@[expose] public section

/-!
# Factor laws and complementary Poisson splitting, via moments

Products of scalar factors live on the compact interval. A Poisson
factor intensity addition can therefore be checked by moments, not
by adding a separate point-process library. The size-biased and
complementary marks are constructed in a further interface.
-/
noncomputable section
open scoped Topology
open MeasureTheory Response.ER Response.SATModel Response.SAT Real
namespace Response.SATModel.EnergyBridge

def factorListLaw (P : Law) : ℕ → Law
  | 0 => ⟨Measure.dirac fullValue,inferInstance⟩
  | k+1 => pushScalar mult_cont (factorListLaw P k) P

def compoundFactorLaw (d : ℝ) (P : Law) : Law := poissonMix d (factorListLaw P)

theorem factorPair_moment (P Q : Law) (j : ℕ) :
    moment (pushScalar mult_cont P Q) j = moment P j * moment Q j := by
  have hm : (pushScalar mult_cont P Q).toMeasure =
      (independent P Q).map (Function.uncurry Response.SAT.mult) := rfl
  have hc : Continuous (fun x : UnitInterval => x.val^j) := continuous_subtypeVal.pow _
  unfold moment
  rw [hm,integral_map mult_cont.measurable.aemeasurable hc.aestronglyMeasurable]
  change (∫ p : UnitInterval × UnitInterval,(p.1.val*p.2.val)^j ∂P.toMeasure.prod Q.toMeasure) = _
  simp_rw [mul_pow]
  exact integral_prod_mul (μ:=P.toMeasure) (ν:=Q.toMeasure) (fun x : UnitInterval => x.val^j) (fun x : UnitInterval => x.val^j)

theorem factorList_moment (P : Law) (j k : ℕ) :
    moment (factorListLaw P k) j = (moment P j)^k := by
  induction k with
  | zero => simp [moment,factorListLaw,fullValue]
  | succ k ih =>
    rw [factorListLaw,factorPair_moment,ih,pow_succ]

theorem compoundFactor_moment {d : ℝ} (hd : 0≤d) (P : Law) (j : ℕ) :
    moment (compoundFactorLaw d P) j = Real.exp (d*(moment P j-1)) := by
  have ht : Continuous (fun x : UnitInterval => x.val^j) := continuous_subtypeVal.pow _
  have h := Response.SAT.poisson_sum d (factorListLaw P) (Response.SAT.compact_int ht)
  simp only [max_eq_left hd] at h
  apply h.unique
  let a := moment P j
  have hs := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (d*a)).mul_left (Real.exp (-d))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -d+d*a=d*(a-1) by ring] at hs
  refine hs.congr_fun (fun n => ?_)
  change Response.ER.poissonMass d n * moment (factorListLaw P n) j =
     Real.exp (-d) * ((d*a)^n/(n.factorial : ℝ))
  rw [factorList_moment,Response.ER.poissonMass,mul_pow]
  dsimp [a]
  ring

theorem compoundFactor_realArm (d : ℝ) (ρ : Law) :
    compoundFactorLaw d (pushScalar avoid_cont ρ ρ) = armPrior d ρ := by
  have h (j : ℕ) : factorListLaw (pushScalar avoid_cont ρ ρ) j = priorBranch ρ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [factorListLaw,priorBranch,ih]
  unfold compoundFactorLaw armPrior
  rw [funext h]

theorem compoundFactor_add_intensity {d d₀ d₁ : ℝ} (hd : 0≤d) (h₀ : 0≤d₀) (h₁ : 0≤d₁)
    (P P₀ P₁ : Law)
    (h : ∀ j,d*(moment P j-1) = d₀*(moment P₀ j-1)+d₁*(moment P₁ j-1)) :
    compoundFactorLaw d P =
      pushScalar mult_cont (compoundFactorLaw d₀ P₀) (compoundFactorLaw d₁ P₁) := by
  apply Response.SATModel.moment_ext
  intro j
  rw [factorPair_moment,compoundFactor_moment hd,compoundFactor_moment h₀,
    compoundFactor_moment h₁,← Real.exp_add,h]

#print axioms compoundFactor_moment
#print axioms compoundFactor_realArm
#print axioms compoundFactor_add_intensity
end Response.SATModel.EnergyBridge
