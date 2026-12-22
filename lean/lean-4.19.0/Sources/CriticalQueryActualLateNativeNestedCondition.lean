module

public import CriticalQueryActualLateNativeReferenceLongCoreVeto
public import CriticalQueryActualLateReferenceUncap
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_conditional_mass_at {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A : X→Prop) (hA : 0<eventProb P A) (x : X) :
    (nativeConditionalFiniteLaw P A hA).mass x=
      if A x then P.mass x/eventProb P A else 0 := by
  change tiltedMass P (vetoWeight A) x=_
  unfold tiltedMass
  rw [mean_vetoWeight]
  by_cases h : A x <;> simp [vetoWeight,h]

theorem native_nested_finite_conditioning {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A B : X→Prop) (hA : 0<eventProb P A)
    (hB : 0<eventProb (nativeConditionalFiniteLaw P A hA) B)
    (hAB : 0<eventProb P (fun x=>A x∧B x)) :
    nativeConditionalFiniteLaw (nativeConditionalFiniteLaw P A hA) B hB=
      nativeConditionalFiniteLaw P (fun x=>A x∧B x) hAB := by
  apply eqLaw_of_mass
  funext x
  rw [native_conditional_mass_at,native_conditional_mass_at,native_conditional_mass_at]
  by_cases hA' : A x <;> by_cases hB' : B x <;> simp only [hA',hB',ite_true,ite_false,
    false_and,and_false,true_and,zero_div]
  rw [native_conditioned_eventProb_ratio,div_div_div_cancel_right₀ hA.ne']

theorem native_conditioning_half_l1_exact {X : Type*} [Fintype X]
    (P : FiniteLaw X) (A : X→Prop) (hA : 0<eventProb P A) :
    halfMassL1 P (nativeConditionalFiniteLaw P A hA)=eventProb P (fun x=>¬A x) := by
  have hP : 0<probability P A := hA
  have hh : nativeConditionalFiniteLaw P A hA=conditionalEventLaw P A hP := by
    apply eqLaw_of_mass
    funext x
    exact native_conditional_mass_at P A hA x
  rw [hh]
  exact fixed_law_conditioning_half_l1 P A hP

theorem native_finite_event_zero_compl {X : Type*} [Fintype X] (P : FiniteLaw X)
    (A : X→Prop) (hA : ¬0<eventProb P A) : eventProb P (fun x=>¬A x)=1 := by
  have h := probability_compl_sum P A
  change eventProb P A+eventProb P (fun x=>¬A x)=1 at h
  linarith [eventProb_nonneg P A]

theorem native_positive_event_has_atom {X : Type*} [Fintype X] (P : FiniteLaw X)
    (A : X→Prop) (hA : 0<eventProb P A) :
    ∃x,A x∧0<P.mass x := by
  by_contra! h
  have hZ : eventProb P A=0 := by
    unfold eventProb
    apply sum_eq_zero
    intro x _
    by_cases hx : A x
    · rw [ite_eq_left hx]
      exact le_antisymm (h x hx) (P.nonneg x)
    · rw [ite_eq_right hx]
  linarith

#print axioms native_nested_finite_conditioning
#print axioms native_conditioning_half_l1_exact
end
end JSP960.CriticalQuery.FixedSample

