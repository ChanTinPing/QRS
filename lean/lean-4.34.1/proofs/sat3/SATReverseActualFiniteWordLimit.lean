module

public import SATReverseFiniteWeightContinuity
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

/-! XXVI §5 on a fixed finite retained set of words. Each word has
coefficient p(word)/∏ p(symbol at slot), and each incoming report
contributes its corresponding posterior coordinate. At a fixed set
of positive limiting symbols the finitely many coefficients lie
in some fixed box; represent this as B times a unit-interval vector. -/
noncomputable section
open scoped Classical BigOperators Topology NNReal BoundedContinuousFunction
open Set Filter Finset MeasureTheory
namespace Response.SATModel.ReverseReport

variable {J JOut W D I : Type*} [Countable J] [Fintype W] [Fintype D]

abbrev WeightedWordInput (W D J : Type*) := (W→unitInterval) × (D→CompactPosterior J)

def weightedWordLikelihood (B : ℝ≥0) (tags : W→D→J) (z : WeightedWordInput W D J) (w : W) : ℝ≥0 :=
  B*(z.1 w : ℝ).toNNReal * ∏ d,(compactPosteriorCoeff (tags w d)) (z.2 d)

omit [Countable J] [Fintype W] in
theorem weightedWordLikelihood_continuous (B : ℝ≥0) (tags : W→D→J) :
    Continuous (weightedWordLikelihood B tags) := by
  apply continuous_pi
  intro w
  exact (continuous_const.mul
    (continuous_real_toNNReal.comp (continuous_subtypeVal.comp ((continuous_apply w).comp continuous_fst)))).mul
    (continuous_finsetProd _ (fun d _=>
      (compactPosteriorCoeff (tags w d)).continuous.comp ((continuous_apply d).comp continuous_snd)))

def actualFiniteWordTest (B : ℝ≥0) (tags : W→D→J) (out : W→JOut) (f : CompactPosterior JOut→ᵇ ℝ) :
    C(WeightedWordInput W D J,ℝ) :=
  ⟨fun z => finiteLikelihoodWeightedReport out f (weightedWordLikelihood B tags z),
    (finiteLikelihoodWeightedReport_continuous out f).comp (weightedWordLikelihood_continuous B tags)⟩

theorem actualFiniteWordTest_joint_limit (F : Filter I)
    (B : ℝ≥0) (tags : W→D→J) (out : W→JOut) (f : CompactPosterior JOut→ᵇ ℝ)
    (a : I→(W→unitInterval)) (a₀ : W→unitInterval) (ha : Tendsto a F (𝓝 a₀))
    (Γ : I→D→ProbabilityMeasure (CompactPosterior J)) (Γ₀ : D→ProbabilityMeasure (CompactPosterior J))
    (hΓ : ∀ d,Tendsto (fun i=>Γ i d) F (𝓝 (Γ₀ d))) :
    Tendsto (fun i=>∫ q,actualFiniteWordTest B tags out f (a i,q)
      ∂(ProbabilityMeasure.pi (Γ i) : Measure _)) F
      (𝓝 (∫ q,actualFiniteWordTest B tags out f (a₀,q) ∂(ProbabilityMeasure.pi Γ₀ : Measure _))) := by
  let H := actualFiniteWordTest B tags out f
  have hPi : Tendsto (fun i=>ProbabilityMeasure.pi (Γ i)) F (𝓝 (ProbabilityMeasure.pi Γ₀)) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.2 hΓ)
  have hDir := continuous_diracProba.continuousAt.tendsto.comp ha
  have hMix : Tendsto (fun i=>(diracProba (a i)).prod (ProbabilityMeasure.pi (Γ i))) F
      (𝓝 ((diracProba a₀).prod (ProbabilityMeasure.pi Γ₀))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hDir.prodMk_nhds hPi)
  have hOut := (ProbabilityMeasure.continuous_integral_of_compactSpace H).continuousAt.tendsto.comp hMix
  have hEval (c : W→unitInterval) (G : D→ProbabilityMeasure (CompactPosterior J)) :
      (∫ z,H z ∂((diracProba c).prod (ProbabilityMeasure.pi G) : Measure _)) =
      ∫ y,H (c,y) ∂(ProbabilityMeasure.pi G : Measure _) := by
    rw [ProbabilityMeasure.toMeasure_prod]
    change (∫ z,H z ∂(Measure.dirac c).prod (ProbabilityMeasure.pi G : Measure _))=_
    have hi : Integrable H ((Measure.dirac c).prod (ProbabilityMeasure.pi G : Measure _)) :=
      H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hi,integral_dirac]
  simpa only [Function.comp_def,hEval,H] using hOut

#print axioms actualFiniteWordTest_joint_limit


def retainedWordPosteriorEntropy (out : W→JOut) : CompactPosterior JOut→ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun q=>∑ j∈Finset.univ.image out, Real.negMulLog (q.val j : ℝ),
      continuous_finsetSum _ fun j _=>Real.continuous_negMulLog.comp
        (continuous_subtypeVal.comp ((continuous_apply j).comp continuous_subtypeVal))⟩

theorem finiteOutgoingPosterior_zero_outside (out : W→JOut) (a : W→ℝ≥0) (j : JOut)
    (h : j∉Finset.univ.image out) : ((finiteOutgoingPosterior out a).val j : ℝ)=0 := by
  change finiteLikelihoodAt out j a / finiteLikelihoodTotal a=0
  have h0 : finiteLikelihoodAt out j a=0 := by
    unfold finiteLikelihoodAt
    apply sum_eq_zero
    intro w _
    have hw : out w≠j := fun he=>h (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,he⟩)
    simp [hw]
  rw [h0,zero_div]

theorem actualRetainedWordEntropy_joint_limit (F : Filter I)
    (B : ℝ≥0) (tags : W→D→J) (out : W→JOut)
    (a : I→(W→unitInterval)) (a₀ : W→unitInterval) (ha : Tendsto a F (𝓝 a₀))
    (Γ : I→D→ProbabilityMeasure (CompactPosterior J)) (Γ₀ : D→ProbabilityMeasure (CompactPosterior J))
    (hΓ : ∀ d,Tendsto (fun i=>Γ i d) F (𝓝 (Γ₀ d))) :
    Tendsto (fun i=>∫ q,actualFiniteWordTest B tags out (retainedWordPosteriorEntropy out) (a i,q)
      ∂(ProbabilityMeasure.pi (Γ i) : Measure _)) F
      (𝓝 (∫ q,actualFiniteWordTest B tags out (retainedWordPosteriorEntropy out) (a₀,q)
        ∂(ProbabilityMeasure.pi Γ₀ : Measure _))) :=
  actualFiniteWordTest_joint_limit F B tags out (retainedWordPosteriorEntropy out) a a₀ ha Γ Γ₀ hΓ

#print axioms finiteOutgoingPosterior_zero_outside
#print axioms actualRetainedWordEntropy_joint_limit

end Response.SATModel.ReverseReport
