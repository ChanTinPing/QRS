module

public import TrueFourCycleEffectiveSignedResourceProxyPathStaticWordPin
public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedInjectiveWords
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

/-- Reindex a sum over ordered endpoint fibres as one full word sum.
The physical mask depends on the SAME first and last labels, and
is neither dropped nor replaced by an independent factor. -/
theorem effective_proxy_endpoint_word_fold (L : ℕ) (M : I→I→ℝ)
    (f : (Fin (L+1)→I)→ℝ) :
    (∑ a : I,∑ b : I,M a b*
      (∑ w : {w : Fin (L+1)→I // w 0=a ∧ w (Fin.last L)=b},f w.val)) =
    ∑ a : I,∑ y : Fin L→I,M a ((Fin.cons (α:=fun _ : Fin (L+1) => I) a y) (Fin.last L))*f (Fin.cons (α:=fun _ : Fin (L+1) => I) a y) := by
  classical
  let X := Σ p : I×I,{w : Fin (L+1)→I // w 0=p.1 ∧ w (Fin.last L)=p.2}
  let e : X≃(Fin (L+1)→I) :=
    { toFun := fun p=>p.2.val
      invFun := fun w=>⟨(w 0,w (Fin.last L)),⟨w,rfl,rfl⟩⟩
      left_inv := by
        rintro ⟨⟨a,b⟩,⟨w,h₁,h₂⟩⟩
        dsimp only at h₁ h₂
        subst a
        subst b
        rfl
      right_inv := fun _=>rfl }
  calc
    _ = ∑ x : X,M x.1.1 x.1.2*f x.2.val := by
      simp only [X,Fintype.sum_sigma,Fintype.sum_prod_type,mul_sum]
    _ = ∑ w : Fin (L+1)→I,M (w 0) (w (Fin.last L))*f w := by
      calc
        _ = ∑ x : X,M (e x 0) (e x (Fin.last L))*f (e x) := by
          apply sum_congr rfl
          intro x _
          exact (by
            dsimp only [e,Equiv.coe_fn_mk]
            rw [x.2.property.1,x.2.property.2])
        _ = _ := e.sum_comp (fun w => M (w 0) (w (Fin.last L))*f w)
    _ = _ := by
      rw [effective_proxy_word_sum_cons]
      simp

#print axioms effective_proxy_endpoint_word_fold
end
end JSP960.TrueFourCycle
