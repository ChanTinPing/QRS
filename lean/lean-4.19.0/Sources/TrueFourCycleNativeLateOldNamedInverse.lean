module

public import TrueFourCycleNativeLateActualNamedPortfolio
@[expose] public section

/-! A paid old named clock is encoded by its own ordinal and one
original phase; the old parent ordinal is not independently chosen.
This prevents an extra L^L term for the old named part. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def decodedOldConeParent (dir : Bool) (clock : Fin L) : Option (Fin L) :=
  if dir then
    if h : 0<clock.val then some ⟨clock.val-1,by omega⟩ else none
  else
    if h : clock.val+1<L then some ⟨clock.val+1,h⟩ else none

theorem decoded_old_cone_parent_is_the_actual_caller
    (dir : Bool) (i j : Fin L) (h : (j.val:ℤ)=coneIncomingMarkIndex dir i) :
    decodedOldConeParent dir j=some i := by
  cases dir
  · have hj : j.val+1=i.val := by simp [coneIncomingMarkIndex] at h; omega
    have hh : j.val+1<L := hj ▸ i.isLt
    simp only [decodedOldConeParent,Bool.false_eq_true,ite_false,dite_eq_left hh]
    exact congrArg some (Fin.ext hj)
  · have hj : i.val+1=j.val := by simp [coneIncomingMarkIndex] at h; omega
    have hh : 0<j.val := by omega
    simp only [decodedOldConeParent,ite_true,dite_eq_left hh]
    exact congrArg some (Fin.ext (by change j.val-1=i.val; omega))

theorem actual_old_named_paid_pin_has_exact_decoded_parent_and_clock
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (ban : Finset Offer)
    (dir : Bool) (i j : Fin L)
    (S : ScopedStage Root g os B Rep)
    (c : Call Root g os B) (o : Address Root g os B) (hCat : o∈catalog c)
    (hO : o.2=τ j)
    (hParent : (physicalCall c).parent=some (τ i).val)
    (hFocus : (physicalCall c).focus=coneIncomingCharge v vs dir i)
    (hGone : (τ j).val∈ban) :
    decodedOldConeParent dir j=some i ∧
      scopedStageClock seed ban S o=(.inl (τ j),S.select (τ j).val) := by
  have h := actual_paying_cone_gate_has_shifted_index
    (actualPresentation Root g os B hinit) v vs hv (fun i=>(τ i).val) hτ dir hCat i j
    (congrArg Subtype.val hO) hParent hFocus
  refine ⟨decoded_old_cone_parent_is_the_actual_caller dir i j h,?_⟩
  unfold scopedStageClock predictableScopedReplayClock
  have hA : o.2.val∈ban := hO.symm ▸ hGone
  rw [dite_eq_left hA,hO]

end
end JSP960.TrueFourCycle
