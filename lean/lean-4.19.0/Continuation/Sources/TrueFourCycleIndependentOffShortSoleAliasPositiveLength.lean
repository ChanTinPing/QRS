module

public import TrueFourCycleIndependentOffShortSoleAliasMeetingColumnBound
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Both empty arms would end at the two exits of the very same
actual birth. Equal physical foci force the same formal exit when
the birth paint is injective on its three corners. Either way
the two same-type terminal marks could not be distinct. -/
theorem off_short_sole_alias_has_positive_arm
    {BirthExit Mark : Type*}
    (paintEdge : BirthExit→Edge) (next : BirthExit→Offer→Mark)
    (u w : BirthExit) (τ : Offer) (a b : ℕ)
    (hBirth : paintEdge u=paintEdge w→u=w)
    (hEmpty : a+b=0→paintEdge u=paintEdge w)
    (hDistinct : a+b=0→next u τ≠next w τ) :
    0<a+b := by
  by_contra! hn
  have hzero : a+b=0 := by omega
  exact hDistinct hzero (congrArg (fun e=>next e τ) (hBirth (hEmpty hzero)))

/-- Every old eligible marked offer through the *same actual* meeting
edge is determined by one enrolled third label. The terminal type
is counted only once; no clock inequality is used here. -/
theorem off_short_sole_alias_old_marks_le_enrolled
    (A : Finset Offer) (U : Finset ℕ) (tip : Offer→ℕ)
    (hTip : ∀ τ∈A,tip τ∈U)
    (hSame : ∀ a∈A,∀ b∈A,tip a=tip b→a=b) :
    A.card≤U.card := by
  exact (Finset.card_image_iff.mpr hSame).symm ▸
    Finset.card_le_card (show A.image tip⊆U from by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact hTip t ht)

end
end JSP960.TrueFourCycle
