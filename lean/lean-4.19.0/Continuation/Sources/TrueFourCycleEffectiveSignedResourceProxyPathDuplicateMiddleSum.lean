module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateAssembledIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Sum exactly k internal physical labels of a length k+1 central
word. The last label is fixed by the opposite exterior arm, so
there is no additional labelled endpoint multiplicity. -/
theorem effective_proxy_duplicate_middle_fixed_target_sum
    (F G : ℝ→Matrix I I ℝ) (k : ℕ) (a b : Fin (k+1)→ℝ) (u v : I) :
    (∑ w : Fin k→I,∏ i : Fin (k+1),effectiveDuplicateWeightOnWalk F G a b u (Fin.snoc w v) i) =
      effectiveDuplicatePathProduct F G (k+1) a b u v := by
  rw [effective_duplicate_product_walk_expansion]
  let e := Fin.snocEquiv (fun _ : Fin (k+1)=>I)
  let f := fun w : Fin (k+1)→I=>if effectiveWalkTarget u w=v then
    ∏ i,effectiveDuplicateWeightOnWalk F G a b u w i else 0
  change _=∑ w,f w
  rw [←e.sum_comp f,Fintype.sum_prod_type]
  have he (t : I) (w : Fin k→I) : e (t,w)=Fin.snoc w t := rfl
  simp_rw [he]
  rw [sum_eq_single v]
  · simp [f,effectiveWalkTarget,Fin.snoc_last]
  · intro t _ ht
    apply sum_eq_zero
    intro z _
    simp [f,effectiveWalkTarget,Fin.snoc_last,ht]
  · simp

#print axioms effective_proxy_duplicate_middle_fixed_target_sum
end
end JSP960.TrueFourCycle
