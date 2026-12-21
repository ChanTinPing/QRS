module

public import TrueFourCycleIndependentOffShortExactPairAdmittedGlue
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

def offNativeTrunkNoParent {G : Graph} {T : Finset Offer} :
    Option Offer → List (OffNativeTrunkStep G T) → Prop
  | _,[]=>True
  | p,a::D=>some a.face.val≠p ∧ offNativeTrunkNoParent (some a.face.val) D

/-- Inverse of the native decorated path lift. The type of a previous
face, rather than its chosen child, is excluded at the next step. -/
theorem off_native_decorated_raw_allowed {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (D : List (OffNativeTrunkStep G T)) :
    ∀ e f p, offNativeTrunkChain hw e D f →
      (degreeGateAllowedWord T e.val p (D.map OffNativeTrunkStep.raw) ↔
       offNativeTrunkNoParent p D) := by
  induction D with
  | nil => simp [degreeGateAllowedWord,offNativeTrunkNoParent]
  | cons x D ih =>
    intro e f p hx
    have h0 : x.start=e := hx.1
    have hE : e.val∈x.face.val.edges := h0 ▸
      (mem_faceEdges.mp ((mem_physicalFace G T hw x.face x.start).mp hx.2.1))
    have hF := mem_faceEdges.mp ((mem_physicalFace G T hw x.face x.finish).mp hx.2.2.1)
    have hNe : x.finish.val≠e.val := fun he=>hx.2.2.2.1 (h0.trans (Subtype.ext he).symm)
    change (x.face.val∈T ∧ some x.face.val≠p ∧ e.val∈x.face.val.edges ∧
      x.finish.val∈x.face.val.edges ∧ x.finish.val≠e.val ∧
      degreeGateAllowedWord T x.finish.val (some x.face.val) (D.map OffNativeTrunkStep.raw)) ↔ _
    rw [ih x.finish f (some x.face.val) hx.2.2.2.2]
    simp [x.face.property,hE,hF,hNe,offNativeTrunkNoParent]

/-- Decorating an original raw trunk does not add extra choices:
once its incoming pivot is fixed, every subsequent actual start
is already the previous selected child. -/
theorem off_native_decorated_raw_injective {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (D : List (OffNativeTrunkStep G T)) :
    ∀ E e f g, offNativeTrunkChain hw e D f → offNativeTrunkChain hw e E g →
      D.map OffNativeTrunkStep.raw=E.map OffNativeTrunkStep.raw → D=E := by
  induction D with
  | nil =>
    intro E e f g hD hE h
    exact (List.map_eq_nil_iff.mp h.symm).symm
  | cons x D ih =>
    intro E e f g hD hE h
    cases E with
    | nil => simp at h
    | cons y E =>
      obtain ⟨hxy,hTail⟩ := List.cons.inj h
      have hf : x.face=y.face := Subtype.ext (congrArg Prod.fst hxy)
      have hg : x.finish=y.finish := Subtype.ext (congrArg Prod.snd hxy)
      have he : x.start=y.start := hD.1.trans hE.1.symm
      have hEq : x=y := by cases x; cases y; simp_all
      subst y
      exact congrArg (List.cons x) (ih E x.finish f g hD.2.2.2.2 hE.2.2.2.2 hTail)

end
end JSP960.TrueFourCycle
