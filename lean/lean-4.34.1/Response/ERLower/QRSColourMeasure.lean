module

public import Response.ERLower.QRSColourCompactChart
public import Response.ER.Kernel
@[expose] public section

/-! The true two-copy query on compact probability measures. Signed
copies are differences of whole laws, never independently coloured
versions of the same marked background. -/
open scoped Classical BigOperators
open MeasureTheory Real Finset
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]

def compactIntegral (μ : Measure T) [IsProbabilityMeasure μ] : C(T,ℝ) →L[ℝ] ℝ :=
  let L : C(T,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x,f x ∂μ
      map_add' := fun f g =>
        integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r f => integral_const_mul r f }
  L.mkContinuous 1 (fun f => by
    change ‖∫ x,f x ∂μ‖≤1*‖f‖
    simpa using norm_integral_le_of_norm_le_const (μ:=μ)
      (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x))

@[simp] theorem compact_integral_apply (μ : Measure T) [IsProbabilityMeasure μ] (f : C(T,ℝ)) :
    compactIntegral μ f = ∫ x,f x ∂μ := rfl

def reportDifference (μ ν : ProbabilityMeasure T) : C(T,ℝ) →L[ℝ] ℝ :=
  compactIntegral μ.toMeasure-compactIntegral ν.toMeasure

@[simp] theorem report_difference_apply (μ ν : ProbabilityMeasure T) (f : C(T,ℝ)) :
    reportDifference μ ν f = (∫ x,f x ∂μ.toMeasure)-(∫ x,f x ∂ν.toMeasure) := rfl

variable [BorelSpace (T×T)]

def doubleReportDifference (μ ν : ProbabilityMeasure T) : C(T×T,ℝ) →L[ℝ] ℝ :=
  compactIntegral (μ.toMeasure.prod μ.toMeasure) + compactIntegral (ν.toMeasure.prod ν.toMeasure) -
  compactIntegral (μ.toMeasure.prod ν.toMeasure) - compactIntegral (ν.toMeasure.prod μ.toMeasure)

omit [BorelSpace T] in
@[simp] theorem double_report_apply (μ ν : ProbabilityMeasure T) (f : C(T×T,ℝ)) :
    doubleReportDifference μ ν f =
      (∫ z,f z ∂μ.toMeasure.prod μ.toMeasure)+(∫ z,f z ∂ν.toMeasure.prod ν.toMeasure)-
      (∫ z,f z ∂μ.toMeasure.prod ν.toMeasure)-(∫ z,f z ∂ν.toMeasure.prod μ.toMeasure) := rfl

theorem report_product_rankOne (μ ν : ProbabilityMeasure T) :
    rankOneLaw (reportDifference μ ν) (doubleReportDifference μ ν) := by
  intro f g
  simp only [double_report_apply,report_difference_apply,pairTensor,_root_.mul_apply,
    ContinuousMap.comp_apply,ContinuousMap.fst_apply,ContinuousMap.snd_apply,integral_prod_mul]
  ring

def sectionRead (f : C(T×T,ℝ)) (x : T) : C(T,ℝ) :=
  f.comp ⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩

theorem double_report_zero_of_section (μ ν : ProbabilityMeasure T) (f : C(T×T,ℝ))
    (h : ∀ x,reportDifference μ ν (sectionRead f x)=0) :
    doubleReportDifference μ ν f=0 := by
  have hn (x : T) : (∫ y,f (x,y) ∂μ.toMeasure)=∫ y,f (x,y) ∂ν.toMeasure := by
    exact sub_eq_zero.mp (h x)
  have H (ρ σ : ProbabilityMeasure T) :
      (∫ z,f z ∂ρ.toMeasure.prod σ.toMeasure) =
      ∫ x,∫ y,f (x,y) ∂σ.toMeasure ∂ρ.toMeasure :=
    integral_prod f (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [double_report_apply,H,hn]
  ring

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.report_product_rankOne
#print axioms Response.ERLower.QRSColour.double_report_zero_of_section