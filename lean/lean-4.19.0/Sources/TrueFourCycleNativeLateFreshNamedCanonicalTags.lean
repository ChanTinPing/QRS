module

public import TrueFourCycleNativeLateFreshNamedPhysicalTags
public import TrueFourCycleNativeFreshRowEnvelope
@[expose] public section

/-! A paid fresh cone's two resource rows have a canonical
ordering (spoke, rim) once its actual leg is recorded. Choosing
the original witness tag embedding therefore costs no extra labels
and no factor depending on the size of the host catalogue. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {L : ℕ} {I : Type*}

def canonicalConePaidTag (v : ℕ) (vs : Fin (L+1)↪ℕ) (dir : Bool) (i : Fin L)
    (live : coneIncomingCharge v vs dir i⊆g.toFinset) (b : Bool) : HostEdge g :=
  ⟨if b then coneSpoke v vs (coneChargeSpoke dir i) else coneRim vs i,live
    (by cases b <;> simp [coneIncomingCharge])⟩

theorem canonical_cone_paid_tag_mem
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (dir : Bool) (i : Fin L)
    (live : coneIncomingCharge v vs dir i⊆g.toFinset) (b : Bool) :
    (canonicalConePaidTag v vs dir i live b).val∈coneIncomingCharge v vs dir i := by
  cases b <;> simp [canonicalConePaidTag,coneIncomingCharge]

theorem canonical_cone_paid_tags_injective
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (i : I→Fin L) (dir : I→Bool)
    (live : ∀ j,coneIncomingCharge v vs (dir j) (i j)⊆g.toFinset)
    (apart : ∀ j k,j≠k→Disjoint (coneIncomingCharge v vs (dir j) (i j))
      (coneIncomingCharge v vs (dir k) (i k))) :
    Function.Injective (fun z : I×Bool=>canonicalConePaidTag v vs (dir z.1) (i z.1) (live z.1) z.2) := by
  rintro ⟨j,b⟩ ⟨k,c⟩ hh
  have H (u : I) (p : Bool) :=
    canonical_cone_paid_tag_mem v vs (dir u) (i u) (live u) p
  have hKey : j=k := by
    by_contra h
    exact Finset.disjoint_left.mp (apart j k h) (H j b) ((congrArg Subtype.val hh).symm ▸ H k c)
  subst k
  suffices h : b=c from congrArg (Prod.mk j) h
  have hVal := congrArg (fun x : HostEdge g=>x.val) hh
  cases b <;> cases c
  · rfl
  · exact (coneSpoke_ne_coneRim v vs hv _ _ hVal.symm).elim
  · exact (coneSpoke_ne_coneRim v vs hv _ _ hVal).elim
  · rfl

theorem actual_two_paid_rows_transfer_to_canonical_cone_order
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (dir : Bool) (i : Fin L)
    (live : coneIncomingCharge v vs dir i⊆g.toFinset)
    (original : Bool→HostEdge g)
    (hSame : physicalFocus ((Finset.univ : Finset Bool).image original)=coneIncomingCharge v vs dir i)
    (Pass : HostEdge g→Prop) (hPass : ∀ j,Pass (original j)) :
    ∀ j,Pass (canonicalConePaidTag v vs dir i live j) := by
  classical
  intro j
  have h : (canonicalConePaidTag v vs dir i live j).val∈
      physicalFocus ((Finset.univ : Finset Bool).image original) := by
    rw [hSame]
    exact canonical_cone_paid_tag_mem v vs dir i live j
  have hf : canonicalConePaidTag v vs dir i live j ∈(Finset.univ : Finset Bool).image original := by
    obtain ⟨e,he,hE⟩ := Finset.mem_map.mp h
    exact (Subtype.ext hE : e=canonicalConePaidTag v vs dir i live j) ▸ he
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hf
  exact hk ▸ hPass k

end
end JSP960.TrueFourCycle
