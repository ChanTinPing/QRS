module

public import TrueFourCycleNativeNamedChartEntropy
@[expose] public section

/-! The terminal private address attaches to one of the
already declared core resources. Thus its initial tag is
polynomial in link length, not a free host vertex pair.
A named pivot has no private continuation at all. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem directional_frontier_within_required_core (dir : Bool)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (p : Fin (L+1)) :
    directionalFrontier dir v vs p⊆conePathCore v vs := by
  cases dir <;> simp only [directionalFrontier,Bool.false_eq_true,ite_false,ite_true,
    coneForwardReach,coneBackwardReach]
  all_goals
    intro e he
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp he with ho|ho
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,Finset.mem_singleton.mp ho |>.symm⟩
    · apply Finset.mem_union_right
      obtain ⟨j,_,hR⟩ := Finset.mem_image.mp ho
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hR⟩

theorem actual_private_pivot_attachment_in_preplanted_core
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (dir : Bool)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (k : ℕ) (c : Call Root g os B) (p : Fin (L+1))
    (hc : RoutedConePort (actualPresentation Root g os B hinit) dir v vs (fun j=>(τ j).val) c p)
    (hSup : supportedFocus c)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ) (t : ℝ)
    (e : HostEdge g) (a : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,a)) k l r t
        (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    e.val∈conePathCore v vs := by
  obtain ⟨q,_,_,hq⟩ := routed_pivotal_link_visits_exact_required_named_interval hinit ban
    v vs hv dir τ hτ hBan k c p hc hSup l r t (.inr (e,a)) path h
  exact directional_frontier_within_required_core dir v vs q hq

theorem count_physical_ports_within_declared_core
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L) :
    Nat.card {e : HostEdge g // e.val∈conePathCore v vs}≤2*L+2 := by
  let f (e : {e : HostEdge g // e.val∈conePathCore v vs}) :
      {e : Edge // e∈conePathCore v vs} := ⟨e.val.val,e.property⟩
  have hF : Function.Injective f := by
    intro a b h
    have hV : a.val.val=b.val.val := congrArg (fun e : {z : Edge // z∈conePathCore v vs}=>e.val) h
    exact Subtype.ext (Subtype.ext hV)
  refine (Nat.card_le_card_of_injective f hF).trans ?_
  have hC := conePathCore_card v vs hv hL
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe,hC]
  omega

theorem routed_named_pivot_has_no_private_members
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (c : Call Root g os B) (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ) (p : OfferType os)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inl p) k l r t
        (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    routedPrivateMembers ban path=[] := by
  induction k generalizing c t l r path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hc o ho with
      | inl hN =>
        obtain ⟨a,_,rfl,_⟩ := hN
        rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hR⟩
        · rfl
        · exact ih (nextCall a) (eager_child_supported a.1 a.2) (r (.inl a)) r l rest hR
      | inr hP =>
        obtain ⟨e,T,hOff,_,_,_,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban e T hOff
        rcases hMore with ⟨hP,_⟩|⟨_,_,_,hR⟩
        · cases hP
        · obtain ⟨b,hb,hB⟩ := causal_paired_pivot_path_contains_its_mark _ _ _ k _ _ _ _ _ hR
          obtain ⟨d,rfl⟩ := routed_private_pivot_path_has_only_its_initial_tag ban e k (nextCall a)
            (r (.inr (e,a))) r l (.inl p) rest hR b hb
          cases hB

end
end JSP960.TrueFourCycle

