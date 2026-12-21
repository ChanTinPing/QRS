module

public import TrueFourCycleEffectiveSignedResourceProxyPathEndpointWordFold
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeFiberRebaseFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open JSP960.TerminalInvariants JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Positive regret and mixed-time estimates may forget injectivity
and inducedness AFTER the actual closed endpoint fibre is identified.
The physical D·A mask remains in the full word bound. -/
theorem effective_proxy_induced_positive_endpoint_fold {g : Graph} {D : ℝ} (hD : 0<D)
    (u : GraphVertex g) (k : ℕ) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (F : (Fin (k+3)→effectivePhysicalSpoke g u)→ℝ) (hF : ∀ p,0≤F p) :
    let I := effectivePhysicalSpoke g u
    let A := effectivePhysicalLink g u D
    (∑ x : I,∑ y : I,(D*A y x)*
      (∑ p : EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort,F p.val))≤
      ∑ x : I,∑ z : Fin (k+2)→I,
        (D*A ((Fin.cons (α:=fun _ : Fin (k+3)=>I) x z) (Fin.last (k+2))) x)*F (Fin.cons (α:=fun _ : Fin (k+3)=>I) x z) := by
  classical
  intro I A
  rw [←effective_proxy_endpoint_word_fold (k+2) (fun x y : I=>D*A y x) F]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg hD.le (effective_physical_link_nonneg g u hD.le y x))
  rw [effective_proxy_occupied_embedding_word_sum (D:=D) u hSort x y F]
  refine le_trans (b:=∑ p : {p : Fin (k+3) → effectivePhysicalSpoke g u //
      p 0=x ∧ p (Fin.last (k+2))=y}, F p.val) ?_ (le_of_eq ?_)
  · exact sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _=>hF p.val)
  · congr 2
    exact Subsingleton.elim _ _

#print axioms effective_proxy_induced_positive_endpoint_fold
end
end JSP960.TrueFourCycle
