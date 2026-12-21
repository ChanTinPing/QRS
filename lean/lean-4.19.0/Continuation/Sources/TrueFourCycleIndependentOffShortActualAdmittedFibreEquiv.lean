module

public import TrueFourCycleIndependentOffShortAcceptedOneSided
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def offShortOriginalAdmitted (T : Finset Offer) (e : Edge) (d k : ℕ) (τ : Offer)
    (W V : DegreeGateWord) : Prop :=
  DegreeGateWordOfferOK T e d W τ ∧ DegreeGateWordOfferOK T e d V τ ∧
    ∀ i,DegreeGateSharedIndex W V i↔i<k+1

def offShortLocalAdmitted (T : Finset Offer) (e : Edge) (d : ℕ) (τ : Offer)
    (D : OffShortRawParts) : Prop :=
  degreeGateAllowedWord T e none D.earlier ∧
    some D.terminal≠degreeGateWordLast none D.earlier ∧
    DegreeGateWordOfferOK T (degreeGateWordEnd e D.earlier) (d-D.earlier.length)
      ((D.terminal,D.leftStart)::D.left) τ ∧
    DegreeGateWordOfferOK T (degreeGateWordEnd e D.earlier) (d-D.earlier.length)
      ((D.terminal,D.rightStart)::D.right) τ ∧
    ¬DegreeGateSharedIndex ((D.terminal,D.leftStart)::D.left)
      ((D.terminal,D.rightStart)::D.right) 1

/-- Native raw two marks, with their original depth/physical admission,
are equivalent to the single inherited parent test plus two local
marks. Any additional physical restriction is transported literally. -/
def offShortActualAdmittedFibreEquiv (T : Finset Offer) (e : Edge) (d k : ℕ) (τ : Offer)
    (H : DegreeGateWord→DegreeGateWord→Prop) :
    offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e d k τ W V ∧ H W V) ≃
    {D : OffShortRawParts // D.earlier.length=k ∧ offShortLocalAdmitted T e d τ D ∧
      H D.leftWord D.rightWord} :=
  (offShortNativeRawFibreEquiv k _).trans
    { toFun := fun D=>by
        refine ⟨D.val,D.property.1,?_,D.property.2.2⟩
        apply (off_short_exact_pair_admission_iff T e d τ D.val).mp
        simpa only [offShortOriginalAdmitted,D.property.1] using D.property.2.1
      invFun := fun D=>by
        refine ⟨D.val,D.property.1,?_,D.property.2.2⟩
        have h := (off_short_exact_pair_admission_iff T e d τ D.val).mpr D.property.2.1
        simpa only [offShortOriginalAdmitted,D.property.1] using h
      left_inv := fun D=>Subtype.ext rfl
      right_inv := fun D=>Subtype.ext rfl }

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
