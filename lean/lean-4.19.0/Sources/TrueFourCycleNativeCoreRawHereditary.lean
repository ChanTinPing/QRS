module

public import TrueFourCycleNativeCleanCoreChronological
public import TrueFourCycleRawAtSharedCut
@[expose] public section

/-! The raw-cutoff witness is hereditary under all core deletions.
One full physical long-line event covers every potential planted
core on the same bank: no enumeration or division by a planted
core probability is incurred for trimmed singleton raw-depth. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root₁ Root₂ : Type*} {g : Graph} {os : List Offer} {B₁ B₂ : ℕ}

theorem rawReach_trimmed_lifts_to_physical
    (hinit : ∀ T∈os,Eligible g T) (p : OfferType os→ℝ) (ban : Finset Offer)
    (n : ℕ) (c : Call Root₁ g os B₁) (d : Call Root₂ g (trimOffers os ban) B₂)
    (hMatch : TrimMatch ban c d) (t : ℝ)
    (h : RawReach (fun o=>p (thinType ban o.2)) catalog nextCall n d t) :
    RawReach (fun o=>p o.2) catalog nextCall n c t := by
  induction n generalizing c d t with
  | zero => trivial
  | succ n ih =>
    obtain ⟨o,ho,hTime,hTail⟩ := h
    have hType := List.mem_map_of_mem (f:=fun a=>thinType ban a.2) ho
    have hBack := (trimCatalog_type_perm ban c d hMatch).mem_iff.mpr hType
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hBack
    have hCat : a∈catalog c := List.mem_of_mem_filter ha
    have hp : p a.2=p (thinType ban o.2) := congrArg p he
    refine ⟨a,hCat,(show p a.2<t by rw [hp]; exact hTime),?_⟩
    exact ih (nextCall a) (nextCall o) (reduced_next_matches ban hinit c d hMatch a o ha ho he)
      (p a.2) (hp.symm ▸ hTail)

theorem all_trimmed_singletons_shallow_from_one_physical_bank
    {B B' : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (p : OfferType os→ℝ) (d : ℕ) (u : ℝ)
    (hFull : ∀ e : HostEdge g,¬RawReach (fun o : Address Unit g os B=>p o.2)
      catalog nextCall (d+1) (rootCall () {e}) u) :
    ∀ (ban : Finset Offer) (e : HostEdge g),
      ¬RawReach (fun o : Address Unit g (trimOffers os ban) B'=>p (thinType ban o.2))
        catalog nextCall (d+1) (outsideSingleCall ban B' e) u := by
  intro ban e h
  let c : Call Unit g os B := rootCall () {e}
  let c' : Call Unit g (trimOffers os ban) B' := outsideSingleCall ban B' e
  have hM : TrimMatch ban c c' :=
    fresh_root_matches_banned_parent ban c c' rfl (Or.inl rfl) rfl
  exact hFull e (rawReach_trimmed_lifts_to_physical hinit p ban (d+1) c c' hM u h)

end
end JSP960.TrueFourCycle

