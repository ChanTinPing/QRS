module

public import CriticalQueryActualLateNativeReferenceTailFibre
public import CriticalQueryActualLateNativeStopDecomposition
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section

theorem native_conditional_mean_scaled {X : Type*} [Fintype X] (P : FiniteLaw X)
    (A : X→Prop) [DecidablePred A] (hA : 0<eventProb P A) (f : X→ℝ) :
    eventProb P A * pathMean (nativeConditionalFiniteLaw P A hA) f=
      pathMean P (fun x=>if A x then f x else 0) := by
  classical
  unfold pathMean nativeConditionalFiniteLaw
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change eventProb P A*(tiltedMass P (vetoWeight A) x*f x)=P.mass x*(if A x then f x else 0)
  unfold tiltedMass
  rw [mean_vetoWeight]
  by_cases h : A x
  · unfold vetoWeight
    simp only [h,if_true,mul_one]
    field_simp [hA.ne']
  · unfold vetoWeight
    simp [h]

theorem native_finite_key_conditional_zero {X Y : Type*} [Fintype X] [DecidableEq Y]
    (P : FiniteLaw X) (A : X→Prop) [DecidablePred A] (key : X→Y) (f : X→ℝ)
    (hLocal : ∀ y,∀ hPos : 0<eventProb P (fun x=>A x∧key x=y),
      pathMean (nativeConditionalFiniteLaw P (fun x=>A x∧key x=y) hPos) f=0) :
    pathMean P (fun x=>if A x then f x else 0)=0 := by
  classical
  let D := (univ : Finset X).image key
  have hEq : pathMean P (fun x=>if A x then f x else 0)=
    ∑ y∈D,pathMean P (fun x=>if A x∧key x=y then f x else 0) := by
    unfold pathMean
    rw [sum_comm (s:=D)]
    apply sum_congr rfl
    intro x _
    rw [←mul_sum]
    apply congrArg (fun z=>P.mass x*z)
    by_cases hA : A x
    · have hD : key x∈D := mem_image.mpr ⟨x,mem_univ _,rfl⟩
      simp [hA,hD,Finset.sum_ite_eq']
    · simp [hA]
  rw [hEq]
  apply sum_eq_zero
  intro y _
  by_cases h : 0<eventProb P (fun x=>A x∧key x=y)
  · rw [←native_conditional_mean_scaled P (fun x=>A x∧key x=y) h, hLocal y h, mul_zero]
  · unfold pathMean
    apply sum_eq_zero
    intro x _
    by_cases hh : A x∧key x=y
    · have hx : P.mass x=0 := le_antisymm (le_of_not_gt (fun hp=>h (eventProb_of_positive_atom P _ x hh hp))) (P.nonneg x)
      simp [hx]
    · simp [hh]

#print axioms native_finite_key_conditional_zero
end
end JSP960.CriticalQuery.FixedSample
