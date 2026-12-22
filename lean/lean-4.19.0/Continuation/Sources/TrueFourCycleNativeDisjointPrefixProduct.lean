module

public import TrueFourCycleNativePreStableConeClip
public import TrueFourCycleEffectiveMappedPathCovariance
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

/-! Functions of any two disjoint selected coordinate sets of one
finite iid tape factor exactly. Clipping fills outside coordinates by
a constant; it is not conditioning on the discarded coordinates. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set JSP960.BookJointSurvival.FirstRead
noncomputable section

def nativePrefixFill {K : Type*} (A : Set K) (z : A→ℝ) : K→ℝ := by
  classical
  exact fun i=>if hi : i∈A then z ⟨i,hi⟩ else 2

theorem native_prefix_fill_measurable {K : Type*} (A : Set K) :
    Measurable (nativePrefixFill A) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i∈A
  · simpa only [nativePrefixFill,dite_eq_left hi] using (measurable_pi_apply (⟨i,hi⟩ : A))
  · simpa only [nativePrefixFill,dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : A→ℝ => (2:ℝ)))

theorem native_clipped_prefix_is_restrict_then_fill {K : Type*} (A : Set K) (x : K→ℝ) :
    clippedNativePrefixTape A x=nativePrefixFill A (fun i=>x i.1) := by
  classical
  funext i
  by_cases h : i∈A <;> simp [clippedNativePrefixTape,nativePrefixFill,h]

theorem native_two_disjoint_finite_prefixes_have_product
    {K : Type*} [Fintype K] (A B : Set K) [Fintype A] [Fintype B] (hAB : Disjoint A B)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun x : K→ℝ => ((fun i : A=>x i.1),(fun j : B=>x j.1)))
      (PriorityClockLaw.clockMeasure ν)
      ((PriorityClockLaw.clockMeasure (I:=A) ν).prod (PriorityClockLaw.clockMeasure (I:=B) ν)) := by
  classical
  let e : A⊕B↪K := ⟨Sum.elim Subtype.val Subtype.val,by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Subtype.ext h)
      | inr j =>
        have h' : i.val=j.val := h
        exact (Set.disjoint_left.mp hAB i.property (h'.symm ▸ j.property)).elim
    | inr i =>
      cases j with
      | inl j =>
        have h' : i.val=j.val := h
        exact (Set.disjoint_left.mp hAB j.property (h' ▸ i.property)).elim
      | inr j => exact congrArg Sum.inr (Subtype.ext h)⟩
  have hM := clock_marginal_embedding ν e
  have hS := measurePreserving_sumPiEquivProdPi (fun _ : A⊕B=>ν)
  exact hS.comp hM

theorem native_clipped_prefix_integral_product
    {K : Type*} [Fintype K] (A B : Set K) (hAB : Disjoint A B)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (F G : (K→ℝ)→ℝ) (hF : Measurable F) (hG : Measurable G) :
    let μ : Measure (K→ℝ) := PriorityClockLaw.clockMeasure ν
    (∫ x,F (clippedNativePrefixTape A x)*G (clippedNativePrefixTape B x) ∂μ)=
      (∫ x,F (clippedNativePrefixTape A x) ∂μ)*(∫ x,G (clippedNativePrefixTape B x) ∂μ) := by
  classical
  intro μ
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let P : Measure (A→ℝ) := PriorityClockLaw.clockMeasure ν
  let Q : Measure (B→ℝ) := PriorityClockLaw.clockMeasure ν
  let : IsProbabilityMeasure P := by unfold P PriorityClockLaw.clockMeasure; infer_instance
  let : IsProbabilityMeasure Q := by unfold Q PriorityClockLaw.clockMeasure; infer_instance
  let f (z : A→ℝ) := F (nativePrefixFill A z)
  let g (z : B→ℝ) := G (nativePrefixFill B z)
  have hf := hF.comp (native_prefix_fill_measurable A)
  have hg := hG.comp (native_prefix_fill_measurable B)
  have hf' : Measurable (fun z : (A→ℝ)×(B→ℝ)=>f z.1) := hf.comp measurable_fst
  have hg' : Measurable (fun z : (A→ℝ)×(B→ℝ)=>g z.2) := hg.comp measurable_snd
  have hM := native_two_disjoint_finite_prefixes_have_product A B hAB ν
  simp_rw [native_clipped_prefix_is_restrict_then_fill]
  rw [effective_integral_under_measure_preserving hM (fun z => f z.1 * g z.2) (hf'.mul hg'),
    effective_integral_under_measure_preserving hM _ hf',
    effective_integral_under_measure_preserving hM _ hg']
  rw [integral_prod_mul]
  have hF0 : (∫ z : (A→ℝ)×(B→ℝ),f z.1 ∂P.prod Q)=∫ z,f z ∂P :=
    by simpa using integral_prod_mul (μ:=P) (ν:=Q) f (fun _=>(1:ℝ))
  have hG0 : (∫ z : (A→ℝ)×(B→ℝ),g z.2 ∂P.prod Q)=∫ z,g z ∂Q :=
    by simpa using integral_prod_mul (μ:=P) (ν:=Q) (fun _=>(1:ℝ)) g
  rw [hF0,hG0]

end
end JSP960.TrueFourCycle
