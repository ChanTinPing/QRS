module

public import TrueFourCycleNativeActualRouteClockRanks
@[expose] public section

/-! A retained effective private word is decoded by the actual
next-call function, from its attachment and listed host faces.
It does not carry a second choice of physical callers or of
private occurrences. Thus the conditional catalogue word count
is a count of full private row portfolios too. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def decodePrivateRoute (e : HostEdge g) (c : Call Unit g os B) :
    List (OfferType os) → List (PrivateMember g os B)
  | [] => []
  | T::tail => let a := (c,T); (e,a)::decodePrivateRoute e (nextCall a) tail

theorem actual_private_route_decodes_its_compiled_mark_word
    (ban : Finset Offer) (e : HostEdge g) (k : ℕ)
    (c : Call Unit g (trimOffers os ban) B) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inr (e,c))) path) :
    routedPrivateMembers ban path=decodePrivateRoute e c (routedPrivateWord ban path) := by
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
      have hC := (catalog_mem.mp ha).1
      cases a with
      | mk c' T =>
        change c'=c at hC
        subst c'
        change (e,(c,T))::routedPrivateMembers ban rest=
          (e,(c,T))::decodePrivateRoute e (nextCall (c,T)) (routedPrivateWord ban rest)
        apply congrArg (List.cons (e,(c,T)))
        rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hR⟩
        · rfl
        · exact ih (nextCall (c,T)) (r (.inr (e,(c,T)))) r l rest hR

set_option maxHeartbeats 3000000 in
theorem actual_named_route_private_suffix_decodes_from_tag_and_word
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (hCap : k≤B) (c : Call Root g os B) (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) k l r t (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    routedPrivateMembers ban path=decodePrivateRoute e (rootCall () {e}) (routedPrivateWord ban path) := by
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      have hAll := h
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hc o ho with
      | inl hN =>
        obtain ⟨a,_,rfl,_⟩ := hN
        rcases hMore with ⟨hFalse,_⟩|⟨_,_,_,hR⟩
        · cases hFalse
        · exact ih (Nat.le_of_succ_le hCap) (nextCall a) (eager_child_supported a.1 a.2)
            (r (.inl a)) r l rest hR
      | inr hP =>
        obtain ⟨f,T,hOff,_,_,_,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban f T hOff
        have hChain := named_start_private_suffix_has_full_stem_chain hw ban (k+1)
          hCap c hc t l r e y _ hAll
        have hTag : f=e := hChain.1
        subst f
        change (e,a)::routedPrivateMembers ban rest=
          (e,a)::decodePrivateRoute e (nextCall a) (routedPrivateWord ban rest)
        apply congrArg (List.cons (e,a))
        rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hR⟩
        · rfl
        · exact actual_private_route_decodes_its_compiled_mark_word ban e k (nextCall a)
            (r (.inr (e,a))) r l (.inr (e,y)) rest hR

end
end JSP960.TrueFourCycle

