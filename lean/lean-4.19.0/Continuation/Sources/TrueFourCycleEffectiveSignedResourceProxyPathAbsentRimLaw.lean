module

public import TrueFourCycleEffectiveSignedResourceProxyPathCommonArm
public import TrueFourCycleEffectiveSignedResourceProxyPathTailExtension
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

/-- A dummy law used only in algebraic unrestricted walk matrices.
It has zero survival at every physical time, yet every finite
coordinate in the product remains a probability measure. -/
def effectiveProxyAbsentRimLaw : Measure ℝ := volume.restrict (Ioc (-2) (-1))

instance effectiveProxyAbsentRimLaw_isProbability :
    IsProbabilityMeasure effectiveProxyAbsentRimLaw := by
  constructor
  rw [effectiveProxyAbsentRimLaw,Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

theorem effective_proxy_absent_rim_law_zero {t : ℝ} (ht : 0≤t) :
    offLifetimeTail effectiveProxyAbsentRimLaw t=0 := by
  have h : Ioi t∩Ioc (-2:ℝ) (-1)=∅ := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      have hx₁ : t<x := hx
      have hx₂ : x≤(-1:ℝ) := hx'.2
      exact (by linarith : False).elim
    · intro hx
      exact False.elim hx
  unfold offLifetimeTail effectiveProxyAbsentRimLaw
  simp only [Measure.restrict_apply measurableSet_Ioi,h,measure_empty,ENNReal.toReal_zero]

theorem effective_proxy_absent_rim_law_continuous :
    Continuous (offLifetimeTail effectiveProxyAbsentRimLaw) := by
  refine continuous_iff_continuousAt.mpr fun t=>effective_life_tail_continuous_at_no_atom _ ?_
  unfold effectiveProxyAbsentRimLaw
  rw [Measure.restrict_apply (measurableSet_singleton t)]
  exact measure_mono_null inter_subset_left (measure_singleton t)

/-- Algebraic all-pair rim laws extending the physical occupied
resources. No true process interpretation is assigned to invented
matrix words using a diagonal or a missing link. -/
def effectiveProxyFullRimLaw (g : Graph) (u : GraphVertex g)
    (P : CutEdge g→Measure ℝ) (x y : effectivePhysicalSpoke g u) : Measure ℝ :=
  let a := offEndpoint u.val x.1.1
  let b := offEndpoint u.val y.1.1
  if h : a≠b ∧ edge a b∈g.toFinset then P ⟨edge a b,h.2⟩ else effectiveProxyAbsentRimLaw

instance effectiveProxyFullRimLaw_isProbability (g : Graph) (u : GraphVertex g)
    (P : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (P e)]
    (x y : effectivePhysicalSpoke g u) :
    IsProbabilityMeasure (effectiveProxyFullRimLaw g u P x y) := by
  unfold effectiveProxyFullRimLaw
  dsimp only
  split <;> infer_instance

theorem effective_proxy_full_rim_law_continuous (g : Graph) (u : GraphVertex g)
    (P : CutEdge g→Measure ℝ) (hP : ∀ e,Continuous (offLifetimeTail (P e)))
    (x y : effectivePhysicalSpoke g u) :
    Continuous (offLifetimeTail (effectiveProxyFullRimLaw g u P x y)) := by
  unfold effectiveProxyFullRimLaw
  dsimp only
  split
  · exact hP _
  · exact effective_proxy_absent_rim_law_continuous

theorem effective_proxy_full_rim_law_physical (g : Graph) (u : GraphVertex g)
    (P : CutEdge g→Measure ℝ) (x y : effectivePhysicalSpoke g u) {t : ℝ} (ht : 0≤t) :
    offLifetimeTail (effectiveProxyFullRimLaw g u P x y) t =
      effectiveProxyRimField g u (fun e=>offLifetimeTail (P e)) x y t := by
  by_cases h : offEndpoint u.val x.1.1≠offEndpoint u.val y.1.1 ∧
      edge (offEndpoint u.val x.1.1) (offEndpoint u.val y.1.1)∈g.toFinset
  · simp only [effectiveProxyFullRimLaw,effectiveProxyRimField,dite_eq_left h]
  · simp only [effectiveProxyFullRimLaw,effectiveProxyRimField,dite_eq_right h,
      effective_proxy_absent_rim_law_zero ht]

theorem effective_proxy_full_rim_law_symmetric (g : Graph) (u : GraphVertex g)
    (P : CutEdge g→Measure ℝ) (x y : effectivePhysicalSpoke g u) :
    effectiveProxyFullRimLaw g u P x y=effectiveProxyFullRimLaw g u P y x := by
  let a := offEndpoint u.val x.1.1
  let b := offEndpoint u.val y.1.1
  have he : edge a b=edge b a := edge_comm _ _
  by_cases h : a≠b ∧ edge a b∈g.toFinset
  · have h' : b≠a ∧ edge b a∈g.toFinset :=
      ⟨Ne.symm h.1,by rw [←he];exact h.2⟩
    change (if h : a≠b ∧ edge a b∈g.toFinset then P ⟨edge a b,h.2⟩
      else effectiveProxyAbsentRimLaw)=(if h : b≠a ∧ edge b a∈g.toFinset then
        P ⟨edge b a,h.2⟩ else effectiveProxyAbsentRimLaw)
    rw [dite_eq_left h,dite_eq_left h']
    exact congrArg P (Subtype.ext he)
  · have h' : ¬(b≠a ∧ edge b a∈g.toFinset) := fun H=>
      h ⟨Ne.symm H.1,by rw [he];exact H.2⟩
    change (if h : a≠b ∧ edge a b∈g.toFinset then P ⟨edge a b,h.2⟩
      else effectiveProxyAbsentRimLaw)=(if h : b≠a ∧ edge b a∈g.toFinset then
        P ⟨edge b a,h.2⟩ else effectiveProxyAbsentRimLaw)
    rw [dite_eq_right h,dite_eq_right h']

#print axioms effective_proxy_full_rim_law_physical
end
end JSP960.TrueFourCycle
