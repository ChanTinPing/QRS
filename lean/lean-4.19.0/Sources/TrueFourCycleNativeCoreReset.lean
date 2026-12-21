module

public import BookJointSurvivalTrimReset
@[expose] public section

/-! Canonically reset the history of a call after deleting named
internal types. A surviving parent type stays omitted; precisely
a deleted parent becomes absent. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def trimPhysicalParent {os : List Offer} (ban : Finset Offer) :
    Option (OfferType os)→Option (OfferType (trimOffers os ban))
  | none => none
  | some T => if h : T.val∉ban then some ⟨T.val,List.mem_toFinset.mpr
        ((mem_trim_iff os ban T.val).mpr ⟨List.mem_toFinset.mp T.property,h⟩)⟩ else none

def trimPhysicalReset {Root : Type*} {g : Graph} {os : List Offer} {B₁ : ℕ}
    (ban : Finset Offer) (B₂ : ℕ) (c : Call Root g os B₁) :
    Call Unit g (trimOffers os ban) B₂ :=
  ⟨(),History.empty B₂,c.focus,trimPhysicalParent ban c.parent⟩

theorem trimPhysicalReset_match {Root : Type*} {g : Graph} {os : List Offer} {B₁ : ℕ}
    (ban : Finset Offer) (B₂ : ℕ) (c : Call Root g os B₁) :
    TrimMatch ban c (trimPhysicalReset ban B₂ c) := by
  refine ⟨rfl,?_⟩
  intro T ht
  change c.parent.map Subtype.val=some T ↔ (trimPhysicalParent ban c.parent).map Subtype.val=some T
  cases hc : c.parent with
  | none => simp [trimPhysicalParent]
  | some U =>
    by_cases hu : U.val∉ban
    · simp [trimPhysicalParent,hu]
    · have hNe : U.val≠T := fun h=>hu (h.symm ▸ ht)
      simp [trimPhysicalParent,hu,hNe]

def trimmedPresentType {os : List Offer} (ban : Finset Offer) (T : OfferType os) (h : T.val∉ban) :
    OfferType (trimOffers os ban) :=
  ⟨T.val,List.mem_toFinset.mpr ((mem_trim_iff os ban T.val).mpr ⟨List.mem_toFinset.mp T.property,h⟩)⟩

@[simp] theorem thin_trimmedPresentType {os : List Offer} (ban : Finset Offer) (T : OfferType os)
    (h : T.val∉ban) : thinType ban (trimmedPresentType ban T h)=T := rfl

theorem trimmedNext_root_member {Root : Type*} {g : Graph} {os : List Offer} {B₁ : ℕ}
    (ban : Finset Offer) (B₂ : ℕ) (c : Call Root g os B₁) (o : Address Root g os B₁)
    (ho : o∈catalog c) (hOff : o.2.val∉ban) :
    (trimPhysicalReset ban B₂ c,trimmedPresentType ban o.2 hOff)∈catalog (trimPhysicalReset ban B₂ c) := by
  have hh := (trimCatalog_type_perm ban c (trimPhysicalReset ban B₂ c)
    (trimPhysicalReset_match ban B₂ c)).mem_iff.mp
      (List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨ho,decide_eq_true hOff⟩,rfl⟩)
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hh
  have hev : d.2=trimmedPresentType ban o.2 hOff := Subtype.ext (congrArg (fun x : OfferType os=>x.val) he)
  have hEq : d=(trimPhysicalReset ban B₂ c,trimmedPresentType ban o.2 hOff) :=
    Prod.ext (catalog_mem.mp hd).1 hev
  exact hEq ▸ hd

end
end JSP960.TrueFourCycle

