module

public import TrueFourCycleNativeLateLongFreshScope
@[expose] public section

/-! Whole old read lists may be checked separately against the
named port reserve and the deep private reserve. Their
intersection is exactly the one fixed chart's read scope. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
variable {Rep : Type*} [Fintype Rep] {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

theorem old_scope_membership_combines_two_independent_reservations
    (ban : Finset Offer)
    (A B' : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (named : Finset (OfferType os×Rep)) (x : ScopeKeys g os B ban Rep)
    (hA : x∈outsideSelectedNamedAndPrivateCones ban A named)
    (hB : x∈outsideSelectedPrivateCones ban B') :
    x∈outsideSelectedNamedAndPrivateCones ban (A∪B') named := by
  classical
  obtain ⟨hA,hN⟩ := Finset.mem_sdiff.mp hA
  apply Finset.mem_sdiff.mpr
  refine ⟨?_,hN⟩
  obtain ⟨p,r⟩ := x
  cases p with
  | inl p =>
    simp [outsideSelectedPrivateCones]
  | inr z =>
    obtain ⟨e,a⟩ := z
    have hA' := (Finset.mem_filter.mp hA).2
    have hB' := (Finset.mem_filter.mp hB).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro w hw
    rcases hw with hw|hw
    · exact hA' w hw
    · exact hB' w hw

end
end JSP960.TrueFourCycle

