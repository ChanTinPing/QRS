module

public import TrueFourCycleEffectiveSignedResourceProxyPathEndpointWordFold
public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareRepeatCharge
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Move the repeat correction out of one physical endpoint fibre
to the closed bare-walk roster. The closing mask is carried by the
exact finite bijection; it is not replaced by a row-sum estimate. -/
theorem effective_proxy_signed_repeat_endpoint
    {g : Graph} (u : GraphVertex g) {D : ℝ} (hD : 0<D) (L : ℕ)
    (F : (Fin (L+1)→effectivePhysicalSpoke g u)→ℝ)
    (B R : ℝ) (hB : 0≤B)
    (hF : ∀ w,|F w|≤B*(D⁻¹)^L)
    (hZero : ∀ x,(∃ j : Fin L,effectivePhysicalLink g u D (x j.castSucc) (x j.succ)=0)→F x=0) :
    let I := effectivePhysicalSpoke g u
    let A := effectivePhysicalLink g u D
    (∑ x : I,∑ z : Fin L→I,if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x z) then
      (D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x z) (Fin.last L)) x)*effectiveProxyStaticWordWeight A x z else 0)≤R →
    (∑ x : I,∑ y : I,(D*A y x)*
      (∑ w : {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y},
        if ¬Function.Injective w.val then |F w.val| else 0))≤B*R := by
  classical
  intro I A hR
  let f (w : Fin (L+1)→I) := if ¬Function.Injective w then |F w| else 0
  change (∑ x : I,∑ y : I,(D*A y x)*
    (∑ w : {w : Fin (L+1)→I // w 0=x ∧ w (Fin.last L)=y},f w.val))≤_
  refine le_trans (le_of_eq (Eq.trans ?_
    (effective_proxy_endpoint_word_fold L (fun x y : I=>D*A y x) f))) ?_
  · refine sum_congr rfl fun x _=>sum_congr rfl fun y _=>?_
    refine congrArg ((D*A y x)*·) ?_
    congr 2
    exact Subsingleton.elim _ _
  have hEq : (∑ x : I,∑ z : Fin L→I,(D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x z) (Fin.last L)) x)*f (Fin.cons (α:=fun _ : Fin (L+1) => I) x z))=
      ∑ x : I,∑ z : Fin L→I,if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x z) then
        (D*A ((Fin.cons (α:=fun _ : Fin (L+1) => I) x z) (Fin.last L)) x)*|F (Fin.cons (α:=fun _ : Fin (L+1) => I) x z)| else 0 := by
    refine sum_congr rfl fun x _=>sum_congr rfl fun z _=>?_
    unfold f
    by_cases h : Function.Injective (Fin.cons (α:=fun _ : Fin (L+1) => I) x z) <;> simp [h]
  rw [hEq]
  exact effective_proxy_actual_bare_repeat_term_charge u hD L F B R hB hF hZero hR

#print axioms effective_proxy_signed_repeat_endpoint
end
end JSP960.TrueFourCycle
