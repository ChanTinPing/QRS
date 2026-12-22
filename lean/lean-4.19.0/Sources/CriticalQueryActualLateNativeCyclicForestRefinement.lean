module

public import CriticalQueryActualLateNativeCyclicFrozenKey
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {X Z K : Type*} [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype K] [DecidableEq K]

theorem native_eventProb_mapLaw_pullback (P : FiniteLaw X) (f : X→Z) (A : Z→Prop) :
    eventProb (mapLaw P f) A=eventProb P (A ∘ f) := by
  classical
  let B := fun z=>if A z then (1:ℝ) else 0
  have h₁ : eventProb (mapLaw P f) A=pathMean (mapLaw P f) B := by
    unfold eventProb pathMean B
    simp only [mul_ite,mul_one,mul_zero]
  have h₂ : eventProb P (A ∘ f)=pathMean P (B ∘ f) := by
    unfold eventProb pathMean B
    simp only [Function.comp_apply,mul_ite,mul_one,mul_zero]
  rw [h₁,h₂,pathMean_mapLaw]

omit [Fintype K] in
theorem native_conditional_fibre_mapLaw
    (P : FiniteLaw X) (f : X→Z) (key : Z→K) (k : K) :
    nativeFiniteKeyFibre (mapLaw P f) key k=mapLaw (nativeFiniteKeyFibre P (key ∘ f) k) f := by
  classical
  let A := fun z=>key z=k
  let B := fun x=>key (f x)=k
  have hEq : eventProb (mapLaw P f) A=eventProb P B := native_eventProb_mapLaw_pullback P f A
  unfold nativeFiniteKeyFibre
  change (if h : 0<eventProb (mapLaw P f) A then nativeConditionalFiniteLaw _ A h else _) =
    mapLaw (if h : 0<eventProb P B then nativeConditionalFiniteLaw P B h else P) f
  by_cases hB : 0<eventProb P B
  · have hA : 0<eventProb (mapLaw P f) A := hEq.symm ▸ hB
    rw [dite_eq_left hA,dite_eq_left hB]
    apply finite_law_eq_of_path_means
    intro u
    rw [pathMean_mapLaw]
    have h1 := native_conditional_mean_scaled (mapLaw P f) A hA u
    have h2 := native_conditional_mean_scaled P B hB (u ∘ f)
    rw [hEq,pathMean_mapLaw] at h1
    have h3 : (fun x=>if A x then u x else 0) ∘ f = (fun x=>if B x then (u ∘ f) x else 0) := rfl
    rw [h3] at h1
    exact mul_left_cancel₀ hB.ne' (h1.trans h2.symm)
  · rw [dite_eq_right (by simpa only [hEq] using hB),dite_eq_right hB]

theorem native_half_l1_mapLaw_injection
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P Q : FiniteLaw A) (f : A→B) (hf : Function.Injective f) :
    halfMassL1 (mapLaw P f) (mapLaw Q f)=halfMassL1 P Q := by
  classical
  have hd : Nonempty A := by
    by_contra h
    have hA : IsEmpty A := (not_nonempty_iff.mp h)
    have he : (univ : Finset A)=∅ := by ext a; exact (hA.false a).elim
    exact (zero_ne_one : (0:ℝ)≠1) (by simpa only [he,sum_empty] using P.total)
  let a₀ : A := Classical.choice hd
  let g := Function.invFun f
  have hgf : g ∘ f=id := funext (Function.leftInverse_invFun hf)
  have h (M : FiniteLaw A) : mapLaw (mapLaw M f) g=M := by
    rw [map_comp_law,hgf]
    apply finite_law_eq_of_path_means
    intro z
    rw [pathMean_mapLaw]
    rfl
  exact le_antisymm (halfMassL1_mapLaw_contraction _ _ _)
    (by have h' := halfMassL1_mapLaw_contraction (mapLaw P f) (mapLaw Q f) g; rwa [h P,h Q] at h')

#print axioms native_conditional_fibre_mapLaw
#print axioms native_half_l1_mapLaw_injection
end
end JSP960.CriticalQuery.FixedSample

