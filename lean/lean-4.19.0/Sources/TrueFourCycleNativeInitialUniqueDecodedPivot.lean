module

public import TrueFourCycleNativeInitialActualBraceLegs
@[expose] public section

/-! The shared private mark is the last decoded site. Hence a
labelled private chart is charged against one exact marked index,
even when both actual active legs discover its stem. This is an
exact decoding statement under a fixed catalogue, not a union
over all physical or logical pivot names. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem causal_pivotal_route_ends_at_pivot {O Q : Type*}
    (child : O→List O) (key : O→Q) (target : Q) (d : ℕ) (l r : O→ℝ)
    (t : ℝ) (root path : List O)
    (h : PairedPivotPath child key target d l r t root path) :
    ∃ a,path.getLast?=some a ∧ key a=target := by
  induction d generalizing l r t root path with
  | zero => exact h.elim
  | succ d ih =>
    cases path with
    | nil => exact h.elim
    | cons a rest =>
      rcases h.2.2.2.2.2.2 with ⟨hP,rfl⟩|⟨_,_,_,hR⟩
      · exact ⟨a,rfl,hP⟩
      · obtain ⟨b,hB,hM⟩ := ih _ _ _ _ _ hR
        refine ⟨b,?_,hM⟩
        cases rest with
        | nil => cases hB
        | cons u us => exact hB

theorem routed_private_last_member_is_the_shared_mark
    (ban : Finset Offer) (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (k : ℕ) (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ) (t : ℝ)
    (root path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) k l r t root path) :
    (routedPrivateMembers ban path).getLast?=some (e,y) := by
  obtain ⟨a,ha,hKey⟩ := causal_pivotal_route_ends_at_pivot _ _ _ k _ _ _ _ _ h
  have hA : a=.inr (e,y) := by
    cases a with
    | inl a => cases hKey
    | inr a =>
      have hh : (Sum.inr a : EffectiveScopedBase g os B ban)=.inr (e,y) := hKey
      exact congrArg Sum.inr (Sum.inr.inj hh)
  subst a
  clear h hKey
  induction path with
  | nil => cases ha
  | cons x rest ih =>
    cases rest with
    | nil =>
      have hX : x=.inr (e,y) := Option.some.inj ha
      subst x
      rfl
    | cons z rest =>
      have hZ : (routedPrivateMembers ban (z::rest)).getLast?=some (e,y) :=
        ih (by exact ha)
      have hNE : routedPrivateMembers ban (z::rest)≠[] := fun hz=>by simp [hz] at hZ
      cases x with
      | inl x => exact hZ
      | inr x =>
        change (x::routedPrivateMembers ban (z::rest)).getLast?=some (e,y)
        cases hE : routedPrivateMembers ban (z::rest) with
        | nil => exact (hNE hE).elim
        | cons a rest' => simpa only [hE, List.getLast?_cons_cons] using hZ

theorem shared_private_pivot_is_decoded_from_one_charged_word
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (hCap : k≤B) (c : Call Root g os B) (hc : supportedFocus c) (t : ℝ)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) k l r t (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    (decodePrivateRoute e (rootCall (L:=B) () {e}) (routedPrivateWord ban path)).getLast?=some (e,y) := by
  rw [←actual_named_route_private_suffix_decodes_from_tag_and_word hw ban k hCap c hc t l r e y path h]
  exact routed_private_last_member_is_the_shared_mark ban e y k l r t _ path h

end
end JSP960.TrueFourCycle

