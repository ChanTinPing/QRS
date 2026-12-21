module

public import TrueFourCycleIndependentOffShortActualAdmittedFibreEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Keep each local chart distinct, even if its physical pivot and
terminal face are identical to another chart's. -/
def OffShortLocalPort := Offer × Edge × Edge × DegreeGateWord × DegreeGateWord

def offShortPort (D : OffShortRawParts) : OffShortLocalPort :=
  (D.terminal,D.leftStart,D.rightStart,D.left,D.right)

def offShortPortGraft (L : OffShortLocalPort) (P : DegreeGateWord) : OffShortRawParts :=
  { earlier := P, terminal := L.1, leftStart := L.2.1,
    rightStart := L.2.2.1, left := L.2.2.2.1, right := L.2.2.2.2 }

@[simp] theorem off_short_port_graft (L : OffShortLocalPort) (P : DegreeGateWord) :
    offShortPort (offShortPortGraft L P) = L := by
  rcases L with ⟨t,l,r,U,V⟩
  rfl

@[simp] theorem off_short_graft_port (D : OffShortRawParts) :
    offShortPortGraft (offShortPort D) D.earlier = D := by
  cases D
  rfl

/-- Restricted product, with the original compatibility pulled back
literally. Including every port and every compatible trunk once is
not a set image of physical pivot/terminal labels. -/
def offShortPortFibreEquiv (H : OffShortRawParts → Prop) :
    {D // H D} ≃ {x : OffShortLocalPort × DegreeGateWord //
      H (offShortPortGraft x.1 x.2)} where
  toFun D := ⟨(offShortPort D.val,D.val.earlier), by simpa using D.property⟩
  invFun X := ⟨offShortPortGraft X.val.1 X.val.2,X.property⟩
  left_inv D := Subtype.ext (off_short_graft_port D.val)
  right_inv X := Subtype.ext (Prod.ext (off_short_port_graft X.val.1 X.val.2) rfl)

def offShortOriginalPortEquiv (T : Finset Offer) (e : Edge) (d k : ℕ) (τ : Offer)
    (H : DegreeGateWord → DegreeGateWord → Prop) :
    offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e d k τ W V ∧ H W V) ≃
      {x : OffShortLocalPort × DegreeGateWord //
        let D := offShortPortGraft x.1 x.2
        D.earlier.length=k ∧ offShortLocalAdmitted T e d τ D ∧ H D.leftWord D.rightWord} :=
  (offShortActualAdmittedFibreEquiv T e d k τ H).trans (offShortPortFibreEquiv _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
