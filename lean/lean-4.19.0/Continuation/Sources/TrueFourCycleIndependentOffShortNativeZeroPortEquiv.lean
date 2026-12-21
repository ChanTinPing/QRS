module

public import TrueFourCycleIndependentOffShortBoundedActualPortEquiv
public import TrueFourCycleIndependentOffShortSoleAliasGraftDefect
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Certificate for the actual full and local canonical footprints
of one split. `back` is the reversed real incidence chain. -/
structure OffShortNativeFootprintData (G : Graph) (T : Finset Offer) where
  full : Finset ℕ
  «local» : Finset ℕ
  fullPaint : ℕ→ℕ
  localPaint : ℕ→ℕ
  back : List (OffFreshBackwardMove G T)
  start : OffFreshBackwardState G
  formal_card : full.card=Finset.card «local»+back.length
  local_image : Finset.image localPaint «local»=start.2
  full_image : full.image fullPaint=start.2∪(offNativeBackwardNewLabels start back).toFinset

def OffShortNativeFootprintData.fullZero {G : Graph} {T : Finset Offer}
    (D : OffShortNativeFootprintData G T) : Prop :=
  D.full.card-(D.full.image D.fullPaint).card=0

def OffShortNativeFootprintData.cleanLocalBack {G : Graph} {T : Finset Offer}
    (D : OffShortNativeFootprintData G T) : Prop :=
  D.local.card-(D.local.image D.localPaint).card=0 ∧
    ∀ j,¬offFreshActualBadLabelAt D.start D.back j

theorem off_short_native_data_zero_iff {G : Graph} {T : Finset Offer}
    (D : OffShortNativeFootprintData G T) :
    D.fullZero ↔ D.cleanLocalBack :=
  off_short_native_injectivity_split D.full D.local D.fullPaint D.localPaint
    D.back D.start D.formal_card D.local_image D.full_image

/-- Rewrite the literal zero-defect filter on the already bounded
original port equivalence, while keeping exact raw address admission. -/
def offShortNativeZeroPortEquiv {G : Graph} (T : Finset Offer) (e : Edge)
    (d k B L J : ℕ) (τ : Offer)
    (data : DegreeGateWord → DegreeGateWord → OffShortNativeFootprintData G T) :
    offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e d k τ W V ∧
      OffShortInjectiveNativeWindow B L J k W V ∧ (data W V).fullZero) ≃
    {x : OffShortLocalPort × DegreeGateWord //
      let D := offShortPortGraft x.1 x.2
      x.2.length=k ∧ offShortLocalAdmitted T e d τ D ∧
        OffShortInjectivePortWindow B L J k x.1 ∧ (data D.leftWord D.rightWord).cleanLocalBack} :=
  (offShortBoundedOriginalPortEquiv T e d k B L J τ (fun W V=>(data W V).fullZero)).trans
    { toFun := fun x=>⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1,
        (off_short_native_data_zero_iff _).mp x.property.2.2.2⟩
      invFun := fun x=>⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1,
        (off_short_native_data_zero_iff _).mpr x.property.2.2.2⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl }

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
