module

public import TrueFourCycleNativeNamedActualPayment
@[expose] public section

/-! A fixed decoder may reserve later named core clocks (with
their chosen replicas) as unread, as well as entire untouched
private prefixes. Named clocks already read in another replica
do not falsely block the intended coordinate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R Rep : Type*} [Fintype Rep] {g : Graph} {os : List Offer} {B : ℕ}

def namedScopesAsPhysicalReadKeys (ban : Finset Offer)
    (named : Finset (OfferType os×Rep)) : Finset (ScopeKeys g os B ban Rep) := by
  classical exact named.image (fun z=>(.inl z.1,z.2))

def outsideSelectedNamedAndPrivateCones (ban : Finset Offer)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (named : Finset (OfferType os×Rep)) : Finset (ScopeKeys g os B ban Rep) := by
  classical exact outsideSelectedPrivateCones ban late \ namedScopesAsPhysicalReadKeys ban named

theorem named_fresh_pin_outside_combined_old_scope
    (ban : Finset Offer) (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (named : Finset (OfferType os×Rep)) (u : OfferType os×Rep) (hu : u∈named) :
    ((.inl u.1,u.2) : ScopeKeys g os B ban Rep)∉outsideSelectedNamedAndPrivateCones ban late named := by
  classical
  intro h
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨u,hu,rfl⟩)

theorem actual_geometry_stop_is_in_combined_named_and_private_read_scope
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call R g os B) Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hAll : within seen g.toFinset=seed)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (late : Set (HostEdge g×List (OfferType (trimOffers os ban))))
    (named : Finset (OfferType os×Rep)) (hNE : ∀ e w,(e,w)∈late→w≠[]) :
    let P := actualPresentation R g os B hinit
    let U := scopedTimedHistory seed ban D Js
    let G := U.stopAtMarkerGuard (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []
    (∀ e w,(e,w)∈late→¬OldPrivateReadWord seed ban e (G.run x).1 w) →
    (∀ p∈named,((.inl p.1,p.2) : ScopeKeys g os B ban Rep)∉(G.readProgram.run x).1) →
    ∀ q∈(G.readProgram.run x).1,q∈outsideSelectedNamedAndPrivateCones ban late named := by
  classical
  intro P U G hPriv hNamed q hQ
  refine Finset.mem_sdiff.mpr ⟨actual_stopped_geometry_admits_deep_private_cones hinit
    seed seen ban D Js hRoot hWord hCap hAll x late hNE hPriv q hQ,?_⟩
  intro hn
  obtain ⟨p,hP,hEq⟩ := Finset.mem_image.mp hn
  exact hNamed p hP (hEq.symm ▸ hQ)

end
end JSP960.TrueFourCycle

