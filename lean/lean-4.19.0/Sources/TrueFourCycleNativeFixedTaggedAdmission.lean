module

public import TrueFourCycleNativeActualRouteClockRanks
@[expose] public section

/-! Convert paid positive Unit-rooted rows to the canonical
tagged chart. The retained row does not need to remember which
side of the same-leg pivot replacement supplied its proof.
Both versions are literally identical on its off-pivot cone. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ} (ban : Finset Offer)

theorem actual_paid_unit_row_in_fixed_tagged_hybrid {Rep : Type*}
    (x : ScopeKeys g os B ban Rep→ℝ)
    (sx sy : EffectiveScopedBase g os B ban→Rep)
    (pivot : EffectiveScopedBase g os B ban)
    (hAgree : ∀ a,a≠pivot → sx a=sy a)
    (tag : HostEdge g) (c : Call Unit g (trimOffers os ban) B)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hP : ∀ e a,pivot=.inr (e,a) → List.IsPrefix (addressGateWord a) (ter e))
    (q : ℕ) (hCap : c.history.back.length+q≤B) (t : ℝ)
    (hPositive : ∃ b : Bool,privateRowPass (retainedSideCatalog {ter tag} c) q t
      (fun a=>x (.inr (tag,a),(if b then sx else sy) (.inr (tag,a))))) :
    privateRowPass (retainedSideCatalog {ter tag} (attachCallTag tag c)) q t
      (fun a=>x (taggedAttachmentScopeEmbedding ban (a,sx (.inr (a.1.root,unitAddressOfTagged a))))) := by
  obtain ⟨b,hB⟩ := hPositive
  have hRow : privateRowPass (retainedSideCatalog {ter tag} (attachCallTag tag c)) q t
      (fun a=>x (taggedAttachmentScopeEmbedding ban
        (a,(if b then sx else sy) (.inr (a.1.root,unitAddressOfTagged a))))) := by
    rw [tagged_retained_row_pass_iff_unit]
    have hGet : ((fun a=>x (taggedAttachmentScopeEmbedding ban
        (a,(if b then sx else sy) (.inr (a.1.root,unitAddressOfTagged a))))) ∘ attachAddressTag tag)=
        (fun a : Address Unit g (trimOffers os ban) B=>
          x (.inr (tag,a),(if b then sx else sy) (.inr (tag,a)))) := by
      funext a
      change x (.inr (tag,unitAddressOfTagged (attachAddressTag tag a)),
        (if b then sx else sy) (.inr (tag,unitAddressOfTagged (attachAddressTag tag a))))=
        x (.inr (tag,a),(if b then sx else sy) (.inr (tag,a)))
      rw [tag_unitAddress_exact]
    rwa [hGet]
  cases b with
  | true => exact hRow
  | false =>
    let X : EffectiveScopedBase g os B ban→ℝ := fun a=>x (a,sx a)
    let Y : EffectiveScopedBase g os B ban→ℝ := fun a=>x (a,sy a)
    have hKeep : ∀ a,a≠pivot → X a=Y a := by
      intro a ha
      simp [X,Y,hAgree a ha]
    exact (actual_retained_paid_row_invariant_under_own_pivot_swap ban (attachCallTag tag c) ter
      q hCap t pivot hP X Y hKeep).mpr hRow

end
end JSP960.TrueFourCycle

