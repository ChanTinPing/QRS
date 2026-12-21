module

public import TrueFourCycleNativeRoutedCoreBits
@[expose] public section

/-! Even if the preplanted core already has a physical extra,
a positive abstract pivot path has one named prefix and at most
one ordinary attachment. It cannot jump from one private tag to
another or return to a named core coordinate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem routed_catalogue_address_is_named_or_owned_offcore
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (c : Call Root g os B) (hSup : supportedFocus c)
    (a : RealRoutedEffectiveAddress Root g os ban B)
    (ha : a∈realRoutedEffectiveCatalogue ban (.inl c)) :
    (∃ o∈catalog c,a=.inl o ∧ o.2.val∈ban) ∨
      ∃ (e : HostEdge g) (T : OfferType os) (hOff : T.val∉ban),
        (c,T)∈catalog c ∧ e∈c.focus ∧ e.val∈faceEdges T.val ∧
        a=.inr (e,effectiveEntryAddress ban e T hOff) := by
  classical
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
  have hOwner := (catalog_mem.mp ho).1
  rcases o with ⟨d,T⟩
  change d=c at hOwner
  subst d
  by_cases hb : T.val∈ban
  · exact .inl ⟨(c,T),ho,by simp [realRoutedCoreAddress,hb],hb⟩
  · obtain ⟨e,he,hT,hO,_⟩ := effective_first_owner_is_the_true_focus hw c hSup T ho
    exact .inr ⟨e,T,hb,ho,he,hT,by simp [realRoutedCoreAddress,hb,hO]⟩

theorem routed_private_pivot_path_has_only_its_initial_tag
    (ban : Finset Offer) (e : HostEdge g)
    (k : ℕ) (c : Call Unit g (trimOffers os ban) B) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inr (e,c))) path) :
    ∀ q∈path,∃ a,q=.inr (e,a) := by
  induction k generalizing l r c t path with
  | zero => exact (False.elim h)
  | succ k ih =>
    cases path with
    | nil => simp
    | cons o rest =>
      obtain ⟨hHere,_,_,_,_,_,hMore⟩ := h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hHere
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hT
      · exact ⟨a,rfl⟩
      rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hRest⟩
      · simp at hT
      · exact ih (nextCall a) (r (.inr (e,a))) r l _ hRest q hT

set_option maxHeartbeats 2300000 in
theorem routed_actual_pivotal_path_one_private_attachment
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (c : Call Root g os B) (t : ℝ) (hSup : supportedFocus c)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r t (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    ∃ named tail,path=named++tail ∧
      (∀ q∈named,∃ o,q=.inl o ∧ o.2.val∈ban) ∧
      (tail=[] ∨ ∃ e : HostEdge g,∀ q∈tail,∃ a,q=.inr (e,a)) := by
  induction k generalizing l r c t path with
  | zero => exact (False.elim h)
  | succ k ih =>
    cases path with
    | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
    | cons o rest =>
      obtain ⟨hHere,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hSup o hHere with
      | inl hN =>
        obtain ⟨a,_,rfl,hKind⟩ := hN
        have hSupp : supportedFocus (nextCall a) := eager_child_supported a.1 a.2
        rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hRec⟩
        · exact ⟨[.inl a],[],rfl,fun q hq=>⟨a,List.mem_singleton.mp hq,hKind⟩,Or.inl rfl⟩
        · obtain ⟨head,tail,hJoin,hHead,hTail⟩ := ih (nextCall a) (r (.inl a)) hSupp r l _ hRec
          refine ⟨.inl a::head,tail,by rw [hJoin,List.cons_append],?_,hTail⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl|hR
          · exact ⟨a,rfl,hKind⟩
          · exact hHead _ hR
      | inr hP =>
        obtain ⟨e,T,hO,_,_,_,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban e T hO
        refine ⟨[],.inr (e,a)::rest,rfl,by simp,Or.inr ⟨e,?_⟩⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hT
        · exact ⟨a,rfl⟩
        rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hRec⟩
        · simp at hT
        · exact routed_private_pivot_path_has_only_its_initial_tag ban e k (nextCall a)
            (r (.inr (e,a))) r l target rest hRec q hT

end
end JSP960.TrueFourCycle

