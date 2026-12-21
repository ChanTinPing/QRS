module

public import ERChartProducts
public import ERHistoryStrict
@[expose] public section

/-! Testing a compact joint law against a weighted mixture of
continuous observations. It suffices to match pure tensors. -/
noncomputable section
namespace Response.ERLower.Chart
open Filter MeasureTheory Finset Response.ER QRSColour
open scoped Classical Topology

variable {k : ℕ} (hk : 2 ≤ k)
    {I Y : Type} [Fintype I] [TopologicalSpace Y] [CompactSpace Y]
    (e : I → C(Y,T k))

open Response.ER.Probe

variable {D X : Type} [Fintype D] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : Probe.Law D)
    (μ : D → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (b : D → C(X,ℝ)) (φ : D → C(X,Y))

def observeTest (f : C(Y,ℝ)) :=
  avg p (fun i => ∫ z, b i z * f (φ i z) ∂μ i)

variable [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]

include hk in
theorem test_eq (inj : ∀ x y, (∀ i, e i x = e i y) → x = y)
    (nn : ∀ i z, 0 ≤ b i z)
    (test : ∀ r f, (∫ y, productTest e r f y ∂ν) =
      observeTest p μ b φ (productTest e r f)) (f : C(Y,ℝ)) :
    (∫ y, f y ∂ν) = observeTest p μ b φ f := by
  have ig (g : C(Y,ℝ)) : Integrable g ν :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ih (i) (g : C(Y,ℝ)) : Integrable (fun z => b i z * g (φ i z)) (μ i) :=
    ((b i).continuous.mul (g.continuous.comp (φ i).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply product_ext hk e (fun g => ∫ y, g y ∂ν) _ _ _ test inj _ _ _ f
  · intro g h
    exact integral_add (ig g) (ig h)
  · intro g h
    unfold observeTest
    rw [← Probe.add]
    apply congrArg (avg _)
    funext i
    simp only [_root_.add_apply,mul_add,integral_add (ih i g) (ih i h)]
  · exact fun g h le => integral_mono (ig g) (ig h) le
  · intro g h le
    exact Probe.mono p fun i => integral_mono (ih i g) (ih i h)
      fun z => mul_le_mul_of_nonneg_left (le _) (nn i z)
  · intro c
    simp

#print axioms test_eq
end Response.ERLower.Chart
