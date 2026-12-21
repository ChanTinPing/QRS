module

public import TrueFourCycleIndependentOffShortPortDecoratedSum
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Forget the pivot subtype witness, not any path data. The pivot is
already the literal last resource of the original raw trunk. -/
def offShortForgetRawPivot {G : Graph} {T : Finset Offer}
    (e : CutEdge G) (k : ℕ) :
    OffShortPortAtRawPivot T e k →
    {x : OffShortLocalPort × DegreeGateWord //
      x.2.length=k ∧ degreeGateAllowedWord T e.val none x.2}
  | ⟨_, p, P⟩ => ⟨(p,P.val),P.property.1,P.property.2.1⟩

theorem off_short_raw_pivot_forget_bijective {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (k : ℕ) :
    Function.Bijective (offShortForgetRawPivot (T:=T) e k) := by
  constructor
  · rintro ⟨f,p,P⟩ ⟨g,q,Q⟩ hh
    have heq := congrArg Subtype.val hh
    have hp : p=q := congrArg Prod.fst heq
    have hP : P.val=Q.val := congrArg Prod.snd heq
    have hfg : f=g := Subtype.ext (P.property.2.2.symm.trans
      ((congrArg (degreeGateWordEnd e.val) hP).trans Q.property.2.2))
    subst g
    subst q
    have hPQ : P=Q := Subtype.ext hP
    subst Q
    rfl
  · intro W
    obtain ⟨_,f,_,_,hf⟩ := off_native_actual_forward_decorate G T hw W.val.2 e none W.property.2
    exact ⟨⟨f,W.val.1,⟨W.val.2,W.property.1,W.property.2,hf.symm⟩⟩,Subtype.ext rfl⟩

def offShortRawPivotEquiv {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (e : CutEdge G) (k : ℕ) :
    OffShortPortAtRawPivot T e k ≃
    {x : OffShortLocalPort × DegreeGateWord //
      x.2.length=k ∧ degreeGateAllowedWord T e.val none x.2} :=
  Equiv.ofBijective _ (off_short_raw_pivot_forget_bijective hw e k)

end
end JSP960.TrueFourCycle
