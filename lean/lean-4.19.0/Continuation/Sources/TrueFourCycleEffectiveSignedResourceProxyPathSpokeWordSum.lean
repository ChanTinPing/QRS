module

public import TrueFourCycleEffectiveSignedResourceProxyPathSpokeWordEquiv
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The unrestricted endpoint sum is exactly the nested arm sum
used in the finite two-clock chart. No multiplicity comes from
choosing the common vertex or reflecting the right word. -/
theorem effective_proxy_spoke_word_sum (p q : ℕ) (u v : I)
    (f : (Fin (EffectiveSpokePathLength p q+1)→I)→ℝ) :
    (∑ P : {P : Fin (EffectiveSpokePathLength p q+1)→I //
        P 0=u ∧ P (Fin.last (EffectiveSpokePathLength p q))=v},f P.val) =
      ∑ y : Fin q→I,∑ x : Fin p→I,∑ w : I,f (effectiveSpokeAssemble u v w x y) := by
  classical
  let e := effectiveProxySpokeWordEquiv p q u v
  rw [←e.sum_comp (fun P=>f P.val),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

#print axioms effective_proxy_spoke_word_sum
end
end JSP960.TrueFourCycle
