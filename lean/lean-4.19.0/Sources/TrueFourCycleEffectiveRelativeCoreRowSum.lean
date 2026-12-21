module

public import TrueFourCycleEffectiveRelativeCoreRowRemainder
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1100000 in
theorem effective_core_row_drift_error {T : Type*} [DecidableEq T] (R D : Finset T)
    (hD : D⊆R) (w : T→ℝ) (z : ℝ)
    (u v A B C : T→ℝ) {x y J P : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1) (hz : |z|≤x)
    (hu : ∀ a∈R,|u a|≤x) (hv : ∀ a∈R,|v a|≤x)
    (hA : ∀ a∈D,|A a-z|≤y)
    (hB : ∀ a∈D,|B a-u a|≤y) (hC : ∀ a∈D,|C a-v a|≤y)
    (hw : ∀ a∈R,0≤w a)
    (hRemoved : ∑ a∈R \ D,w a≤J) (hKept : ∑ a∈D,w a≤P) :
    let drift := (∑ a∈R \ D,w a*(1+z)) -
        ∑ a∈D,w a*((1+A a)*(1+B a)*(1+C a)-(1+z))
    let l := -∑ a∈R,w a*(u a+v a)
    let source := ∑ a∈R \ D,w a
    |drift-l-source|≤3*J*x+P*(3*y+4*(x+y)^2) := by
  intro drift l source
  let f := fun a=>w a*(1+z)-w a*(-(u a+v a))-w a
  let g := fun a=>w a*((1+A a)*(1+B a)*(1+C a)-(1+z)-(u a+v a))
  have hSplit : (∑ a∈R \ D,w a*(u a+v a))+(∑ a∈D,w a*(u a+v a))=∑ a∈R,w a*(u a+v a) :=
    Finset.sum_sdiff hD
  have hAssem : drift-l-source=(∑ a∈R \ D,f a)-(∑ a∈D,g a) := by
    unfold drift l source f g
    simp_rw [mul_sub,Finset.sum_sub_distrib,mul_neg,Finset.sum_neg_distrib]
    linarith only [hSplit]
  rw [hAssem]
  have hf (a : T) (ha : a∈R \ D) : |f a|≤w a*(3*x) :=
    effective_core_removed_triple_remainder hz (hu a (Finset.mem_sdiff.mp ha).1)
      (hv a (Finset.mem_sdiff.mp ha).1) (hw a (Finset.mem_sdiff.mp ha).1)
  have hg (a : T) (ha : a∈D) : |g a|≤w a*(3*y+4*(x+y)^2) := by
    unfold g
    rw [abs_mul,abs_of_nonneg (hw a (hD ha))]
    exact mul_le_mul_of_nonneg_left
      (effective_core_retained_triple_remainder hx hy hxy hz (hu a (hD ha)) (hv a (hD ha))
        (hA a ha) (hB a ha) (hC a ha)) (hw a (hD ha))
  have hAbs : |(∑ a∈R \ D,f a)-(∑ a∈D,g a)|≤ |∑ a∈R \ D,f a| + |∑ a∈D,g a| := by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (∑ a∈R \ D,f a) 0 (∑ a∈D,g a)
  refine hAbs.trans ?_
  have ht₁ := (Finset.abs_sum_le_sum_abs f _).trans (Finset.sum_le_sum hf)
  have ht₂ := (Finset.abs_sum_le_sum_abs g _).trans (Finset.sum_le_sum hg)
  rw [←Finset.sum_mul] at ht₁ ht₂
  refine (add_le_add ht₁ ht₂).trans ((add_le_add
    (mul_le_mul_of_nonneg_right hRemoved (by positivity : 0≤3*x))
    (mul_le_mul_of_nonneg_right hKept (by positivity : 0≤3*y+4*(x+y)^2))).trans_eq ?_)
  ring

#print axioms effective_core_row_drift_error
end
end JSP960.TrueFourCycle

