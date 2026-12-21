module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativePassivePacked
public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeTimeZero
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Catalog
open scoped BigOperators Classical
noncomputable section

/-- The neutral physical cone is a pair covariance with a unit
passive factor, on the same seed-disabled finite law. The generic
zero-time life lemma concerns every actual port, despite its tetra
file name. No extra terminal survival factor is inserted. -/
theorem effective_proxy_native_neutral_cone_is_pair
    {g : Graph} {os : List Offer} {B L : ℕ}
    (ban : Finset Offer) (e : HostEdge g) (d : ℕ)
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (s : ℝ) :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    effectivePassiveConeMoment μ ν (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) s s 0 =
      (∫ x,effectivePathLeftRead s x*effectivePathRightRead s x ∂P) -
      (∫ x,effectivePathLeftRead s x ∂P)*(∫ x,effectivePathRightRead s x ∂P) := by
  intro P
  have hI : (fun y : ℝ=>pathBoolWeight (decide (0<y)))=
      (Ioi (0:ℝ)).indicator (fun _=>(1:ℝ)) := by
    funext y
    by_cases H : 0<y <;> simp [pathBoolWeight,H,Set.indicator]
  unfold effectivePassiveConeMoment
  rw [hI,integral_indicator measurableSet_Ioi,integral_const]
  have hT0 : nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e (Ioi (0:ℝ))=1 :=
    effective_tetra_native_life_on_timezero (os:=os) (B:=B) ban e d
  simp only [Measure.real,Measure.restrict_apply_univ,hT0,ENNReal.toReal_one,one_smul,one_mul]
  exact (effective_finite_path_covariance_expansion s s μ ν).symm

#print axioms effective_proxy_native_neutral_cone_is_pair
end
end JSP960.TrueFourCycle
