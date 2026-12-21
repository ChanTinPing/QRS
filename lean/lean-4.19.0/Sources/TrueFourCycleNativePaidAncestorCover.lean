module

public import TrueFourCycleNativeReadScopeMarginal
public import TrueFourCycleNativeActualSeedExpansion
public import BookJointSurvivalDistinctChainClocks
@[expose] public section

/-! Mark the physical resource at the end of an old private word.
All older paid words along that route then have both physical
spokes in the enlarged seed. Distinct nonempty words have
disjoint physical focus, so they really can be paid as separate rows. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B m : ℕ}

theorem RegisteredPortWord.retained_birth_of_nonempty_suffix
    (L : BirthLog m) (ban : Finset Offer) (M : Finset Edge)
    {e f : Edge} {x y : List (OfferType (trimOffers os ban))}
    (he : RegisteredPortWord L ban e x) (hf : RegisteredPortWord L ban f y)
    (hNe : x≠[]) (hSuffix : x<:+y) (hRet : f∈L.asResourceForest.retain M) :
    ∃ i : Fin m,∃ b : Bool,e=L.bornEdge i b ∧ i∈L.retainedBirths M := by
  classical
  induction hf generalizing e x with
  | root hf =>
    have hx := hSuffix.length_le
    simp only [List.length_nil,Nat.le_zero,List.length_eq_zero_iff] at hx
    exact (hNe hx).elim
  | @born j b u w hShape hReg ih =>
    rcases List.suffix_cons_iff.mp hSuffix with rfl|hPrev
    · cases he with
      | born i d v hSh _ =>
        have heq : i=j := L.birthVertices_injective (hSh.symm.trans hShape)
        subst i
        exact ⟨j,d,rfl,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hRet⟩⟩
    · have hP := L.asResourceForest.retain_closed M _ hRet _ (L.resourceParent_birth j b)
      exact ih he hNe hPrev hP

theorem retained_old_paid_focus_preplanted
    (L : BirthLog m) (ban : Finset Offer) (M : Finset Edge)
    (focus : Finset Edge)
    (w whole : List (OfferType (trimOffers os ban)))
    (hN : w≠[]) (hS : w<:+whole)
    (res : Edge) (hRes : RegisteredPortWord L ban res whole)
    (hR : res∈L.asResourceForest.retain M)
    (hRows : ∀ e∈focus,RegisteredPortWord L ban e w) :
    focus⊆preplantRetainedPairs L (L.retainedBirths M) := by
  classical
  intro e he
  obtain ⟨i,b,rfl,hi⟩ := (hRows e he).retained_birth_of_nonempty_suffix L ban M hRes hN hS hR
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩)

theorem physically_shared_focus_forces_equal_old_private_word
    (L : BirthLog m) (ban : Finset Offer)
    (u v : Finset Edge) (x y : List (OfferType (trimOffers os ban)))
    (hU : ∀ e∈u,RegisteredPortWord L ban e x)
    (hV : ∀ e∈v,RegisteredPortWord L ban e y) (hNe : x≠y) :
    Disjoint u v := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact hNe ((hU e he).unique (hV e hf) rfl)

end
end JSP960.TrueFourCycle

