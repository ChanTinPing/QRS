module

public import Response.SAT.Powers
public import SATTaggedTransfer
@[expose] public section

/-!
Endpoint calculation for the mother Poisson process. Here W is the
actual unnormalized acceptance probability E[(1-Y)w], not E[w].
-/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Real
open Response.SAT
open Response.ER (UnitInterval Law)

def half : UnitInterval := ⟨1/2, by constructor <;> norm_num⟩

def blank : ChannelLaw := ⟨Measure.dirac (fullValue,fullValue),inferInstance⟩

def jointly (P : ChannelLaw) := mix blank P half

def leftOnly (P : ChannelLaw) : ChannelLaw :=
  highMapMark P (f:=fun x => (fullValue,x.2)) (by fun_prop)

def rightOnly (B : Law) : ChannelLaw :=
  ⟨B.toMeasure.map (fun x => (x,fullValue)), by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

def apart (P : ChannelLaw) (B : Law) (η : UnitInterval) :=
  mix (leftOnly P) (mix blank (rightOnly B) η) half

theorem leftOnly_int (P : ChannelLaw) {f : Input → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(leftOnly P).toMeasure) = ∫ x, f (fullValue,x.2) ∂P.toMeasure := by
  change (∫ x, f x ∂P.toMeasure.map (fun u : Input => (fullValue,u.2))) = _
  exact integral_map (by fun_prop) hf.aestronglyMeasurable

theorem rightOnly_int (B : Law) {f : Input → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(rightOnly B).toMeasure) = ∫ u, f (u,fullValue) ∂B.toMeasure := by
  change (∫ x, f x ∂B.toMeasure.map (fun u => (u,fullValue))) = _
  exact integral_map (by fun_prop) hf.aestronglyMeasurable

theorem mixed_pois {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) (i j : ℕ) :
    mixed (highWeightedPoisson d P) i j = exp (d*(mixed P i j-1)) := by
  have hh : ∀ n, mixed (highWeightedBranch P n) i j = (mixed P i j)^n := by
    intro n
    induction n with
    | zero => simp [mixed,highWeightedBranch,fullValue,mono]
    | succ n ih => rw [highWeightedBranch,mult_mixed,ih,pow_succ]
  have h := poisson_sum d (highWeightedBranch P) (compact_int (mono_cont i j))
  simp only [max_eq_left hd] at h
  apply h.unique
  let a := mixed P i j
  have hs := (NormedSpace.expSeries_div_hasSum_exp (d*a)).mul_left (exp (-d))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -d+d*a=d*(a-1) by ring] at hs
  refine hs.congr_fun fun n => ?_
  change Response.ER.poissonMass d n * mixed (highWeightedBranch P n) i j =
    exp (-d)*((d*a)^n/(n.factorial:ℝ))
  rw [hh,Response.ER.poissonMass,mul_pow]
  dsimp [a]
  ring

theorem joint_endpoint {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) :
    highWeightedPoisson (2*d) (jointly P) = highWeightedPoisson d P := by
  apply mixed_ext
  intro i j
  rw [mixed_pois (by positivity),mixed_pois hd]
  have he : mixed (jointly P) i j = (1+mixed P i j)/2 := by
    unfold jointly mixed
    rw [mix_integral _ _ _ (mono_cont i j)]
    simp only [half,blank,ProbabilityMeasure.coe_mk,integral_dirac,mono,fullValue,one_pow,one_mul]
    ring
  rw [he]
  congr 1
  ring

theorem split_endpoint {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) (B : Law) (η : UnitInterval) :
    highWeightedPoisson (2*d) (apart P B η) =
    pushPair mult_cont (leftOnly (highWeightedPoisson d P))
      (rightOnly (highProductPoisson (d*η.val) B)) := by
  have h₁ (U : ChannelLaw) (i j : ℕ) : mixed (leftOnly U) i j = mixed U i 0 := by
    unfold mixed
    rw [leftOnly_int U (mono_cont i j)]
    simp only [mono,fullValue,one_pow,pow_zero,mul_one]
  have h₂ (V : Law) (i j : ℕ) : mixed (rightOnly V) i j = lawMoment V j := by
    unfold mixed lawMoment
    rw [rightOnly_int V (mono_cont i j)]
    simp only [mono,fullValue,one_pow,one_mul]
  apply mixed_ext
  intro i j
  have he : mixed (apart P B η) i j = (mixed P i 0 + (1-η.val) + η.val*lawMoment B j)/2 := by
    unfold apart
    rw [← h₁ P i j, ← h₂ B i j]
    unfold mixed
    rw [mix_integral _ _ _ (mono_cont i j),mix_integral _ _ _ (mono_cont i j)]
    simp only [half,blank,ProbabilityMeasure.coe_mk,integral_dirac,mono,fullValue,one_pow,one_mul]
    ring
  rw [mixed_pois (by positivity),he,mult_mixed,h₁,h₂,mixed_pois hd,
    highProduct_poissonMoment (mul_nonneg hd η.property.1),← Real.exp_add]
  congr 1
  ring

#print axioms joint_endpoint
#print axioms split_endpoint
end Response.SATSign.Tagged
