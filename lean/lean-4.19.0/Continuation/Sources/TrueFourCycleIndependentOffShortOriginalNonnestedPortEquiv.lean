module

public import TrueFourCycleIndependentOffShortActualZeroSwap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The nonnested test must not disappear when reindexing 3307d484:
an injective positive support can still carry a nested marked offer. -/
def offShortTrueNonnested (τ : Offer) (W V : DegreeGateWord) : Prop :=
  ¬DegreeGateClockCone (W,τ) (V,τ) ∧ ¬DegreeGateClockCone (V,τ) (W,τ)

def offShortOriginalNonnestedPortEquiv {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (d k B L J : ℕ) (τ : Offer)
    (data : DegreeGateWord → DegreeGateWord → OffShortNativeFootprintData G T) :
    let X := offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e.val d k τ W V ∧
      OffShortInjectiveNativeWindow B L J k W V ∧ (data W V).fullZero)
    let Y := {x : OffShortPortDecorated hw e k // offShortPortWindowZero e d k B L J τ data
      (offShortIndexedForget e k (offShortPortDecoratedEquiv hw e k x))}
    let E := offShortOriginalToDecoratedEquiv hw e d k B L J τ data
    {x : X // offShortTrueNonnested τ x.val.1 x.val.2} ≃
      {y : Y // offShortTrueNonnested τ (E.symm y).val.1 (E.symm y).val.2} := by
  intro X Y E
  exact {
    toFun := fun x=>⟨E x.val,by simpa only [Equiv.symm_apply_apply] using x.property⟩
    invFun := fun y=>⟨E.symm y.val,y.property⟩
    left_inv := fun x=>Subtype.ext (E.symm_apply_apply x.val)
    right_inv := fun y=>Subtype.ext (E.apply_symm_apply y.val)
  }

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
