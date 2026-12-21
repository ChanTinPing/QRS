module

public import TrueFourCycleIndependentOffShortRawPivotEquiv
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def offShortIndexedForget {G : Graph} {T : Finset Offer}
    (e : CutEdge G) (k : ℕ) (x : OffShortPortAtRawPivot T e k) :
    OffShortLocalPort × DegreeGateWord := (offShortForgetRawPivot e k x).val

def offShortPortWindowZero {G : Graph} {T : Finset Offer}
    (e : CutEdge G) (d k B L J : ℕ) (τ : Offer)
    (data : DegreeGateWord → DegreeGateWord → OffShortNativeFootprintData G T)
    (x : OffShortLocalPort × DegreeGateWord) : Prop :=
  let D := offShortPortGraft x.1 x.2
  offShortLocalAdmitted T e.val d τ D ∧ OffShortInjectivePortWindow B L J k x.1 ∧
    (data D.leftWord D.rightWord).cleanLocalBack

def offShortOriginalToDecoratedEquiv {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (d k B L J : ℕ) (τ : Offer)
    (data : DegreeGateWord → DegreeGateWord → OffShortNativeFootprintData G T) :
    offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e.val d k τ W V ∧
      OffShortInjectiveNativeWindow B L J k W V ∧ (data W V).fullZero) ≃
    {x : OffShortPortDecorated hw e k // offShortPortWindowZero e d k B L J τ data
      (offShortIndexedForget e k (offShortPortDecoratedEquiv hw e k x))} := by
  let A := offShortNativeZeroPortEquiv T e.val d k B L J τ data
  let E := offShortRawPivotEquiv hw e k
  let K := offShortPortWindowZero e d k B L J τ data
  let R : {x : OffShortPortAtRawPivot T e k // K (offShortIndexedForget e k x)} ≃
      {x : OffShortLocalPort × DegreeGateWord // x.2.length=k ∧ K x} :=
    { toFun := fun x=>⟨(E x.val).val,(E x.val).property.1,x.property⟩
      invFun := fun x=>by
        have hx : degreeGateAllowedWord T e.val none x.val.2 := x.property.2.1.1
        let y := E.symm ⟨x.val,x.property.1,hx⟩
        refine ⟨y,?_⟩
        have he : offShortIndexedForget e k y=x.val :=
          congrArg Subtype.val (E.apply_symm_apply ⟨x.val,x.property.1,hx⟩)
        rw [he]
        exact x.property.2
      left_inv := fun x=>Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun x=>by
        apply Subtype.ext
        have h := E.apply_symm_apply ⟨x.val,x.property.1,x.property.2.1.1⟩
        have hVal := congrArg Subtype.val h
        exact hVal }
  exact A.trans (R.symm.trans (offShortPortDecoratedRestrictedEquiv hw e k
    (fun x=>K (offShortIndexedForget e k x))).symm)

end
end JSP960.TrueFourCycle
