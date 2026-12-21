module

public import TrueFourCycleNativeLateFreshNamedCanonicalTags
public import TrueFourCycleNativeLateOldMixedAssayBank
@[expose] public section

/-! An old paid named call's reset is determined by its decoded
parent ordinal and direction. Both reset edges lie in that
known deleted parent, so the simultaneous pair calibration
is valid when the enlarged old ban removes it. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B B' L : ℕ}

theorem paid_named_old_reset_is_the_fixed_canonical_pair
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (dir : Bool) (i : Fin L) (T : OfferType os)
    (hNamed : faceVerts T.val={v,vs i.castSucc,vs i.succ})
    (assayBan : Finset Offer) (hGone : T.val∈assayBan)
    (c : Call Root g os B) (hParent : (physicalCall c).parent=some T.val)
    (hFocus : (physicalCall c).focus=coneIncomingCharge v vs dir i)
    (live : coneIncomingCharge v vs dir i⊆g.toFinset) :
    let e := canonicalConePaidTag v vs dir i live true
    let f := canonicalConePaidTag v vs dir i live false
    e≠f ∧ trimPhysicalReset assayBan B' c=rootCall () {e,f} ∧
      T.val∉(trimOffers os assayBan).toFinset ∧ e.val∈faceEdges T.val ∧ f.val∈faceEdges T.val := by
  classical
  intro e f
  have hP : c.parent=some T := by
    cases hp : c.parent with
    | none =>
      change c.parent.map Subtype.val=some T.val at hParent
      rw [hp] at hParent
      cases hParent
    | some p =>
      change c.parent.map Subtype.val=some T.val at hParent
      rw [hp] at hParent
      change some p.val=some T.val at hParent
      exact congrArg some (Subtype.ext (Option.some.inj hParent))
  have hF : c.focus={e,f} := by
    ext p
    rw [←physicalFocus_mem_iff c p]
    change p.val∈(physicalCall c).focus ↔ _
    rw [hFocus]
    simp only [coneIncomingCharge,Finset.mem_insert,Finset.mem_singleton]
    change p.val=e.val ∨ p.val=f.val ↔ p=e ∨ p=f
    exact or_congr ⟨fun h=>Subtype.ext h,congrArg Subtype.val⟩ ⟨fun h=>Subtype.ext h,congrArg Subtype.val⟩
  have hD : e≠f := by
    intro h
    have hh := congrArg (fun e : HostEdge g=>e.val) h
    exact coneSpoke_ne_coneRim v vs hv _ _ hh
  have hSub := coneIncomingCharge_subset_gate v vs hv dir T.val i hNamed
  refine ⟨hD,native_named_old_reset_is_root_of_its_decoded_port assayBan c {e,f} T hP hGone hF,?_ ,
    hSub (canonical_cone_paid_tag_mem v vs dir i live true),
    hSub (canonical_cone_paid_tag_mem v vs dir i live false)⟩
  intro h
  exact ((mem_trim_iff os assayBan T.val).mp (List.mem_toFinset.mp h)).2 hGone

end
end JSP960.TrueFourCycle
