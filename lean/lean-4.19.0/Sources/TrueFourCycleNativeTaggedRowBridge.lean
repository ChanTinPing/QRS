module

public import TrueFourCycleNativeExactOldSlices
public import TrueFourCycleNativeDecodedLateCones
public import TrueFourCycleNativeConcretePaidOffcore
@[expose] public section

/-! The active-path witness was priced on its Unit-rooted private
recursion. The continuation's iid bank instead uses the initial
host resource as the root tag. This is an exact change of name,
including the full side rows and gates, not a new random replay. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ} {T : Type*}

def attachCallTag (e : T) (c : Call Unit g os B) : Call T g os B :=
  ⟨e,c.history,c.focus,c.parent⟩

def attachAddressTag (e : T) (a : Address Unit g os B) : Address T g os B :=
  (attachCallTag e a.1,a.2)

theorem tag_unitAddress_exact (e : T) (a : Address Unit g os B) :
    unitAddressOfTagged (attachAddressTag e a)=a := by
  rcases a with ⟨⟨⟨⟩,h,f,p⟩,u⟩
  rfl

theorem attach_tag_next (e : T) (a : Address Unit g os B) :
    nextCall (attachAddressTag e a)=attachCallTag e (nextCall a) := rfl

theorem attach_tag_catalog (e : T) (c : Call Unit g os B) :
    catalog (attachCallTag e c)=(catalog c).map (attachAddressTag e) := by
  classical
  simp [catalog,physicalCall,attachCallTag,attachAddressTag,List.map_map,Function.comp_def]

theorem attach_tag_retained_catalog
    (e : T) (c : Call Unit g os B) (W : Set (List (OfferType os))) :
    retainedSideCatalog W (attachCallTag e c)=
      (retainedSideCatalog W c).map (attachAddressTag e) := by
  classical
  unfold retainedSideCatalog
  rw [attach_tag_catalog,List.filter_map]
  rfl

set_option maxHeartbeats 1800000 in
theorem scanner_answer_under_exact_address_renaming
    {X Y : Type*} (key : X→Y) (C : X→List X) (D : Y→List Y)
    (hC : ∀ q,D (key q)=(C q).map key)
    (get : Y→ℝ) (k : ℕ) (s : ℝ) (row : List X) :
    ((scanner D k s (row.map key)).run get).2 =
      ((scanner C k s row).run (get∘key)).2 := by
  induction k generalizing s row with
  | zero => rfl
  | succ k ih =>
    have ht : ((scanner D (k+1) s (row.map key)).run get).2=true ↔
        ((scanner C (k+1) s row).run (get∘key)).2=true := by
      rw [scanner_succ_survives_iff,scanner_succ_survives_iff]
      simp only [List.forall_mem_map,Function.comp_apply,hC,ih]
    cases hL : ((scanner D (k+1) s (row.map key)).run get).2 <;>
      cases hR : ((scanner C (k+1) s row).run (get∘key)).2 <;> simp_all

theorem tagged_retained_row_pass_iff_unit
    (tag : T) (c : Call Unit g os B) (terminal : Set (List (OfferType os)))
    (fuel : ℕ) (s : ℝ) (get : Address T g os B→ℝ) :
    privateRowPass (retainedSideCatalog terminal (attachCallTag tag c)) fuel s get ↔
    privateRowPass (retainedSideCatalog terminal c) fuel s (get∘attachAddressTag tag) := by
  classical
  unfold privateRowPass
  rw [attach_tag_retained_catalog]
  exact Eq.congr_left (scanner_answer_under_exact_address_renaming
    (attachAddressTag tag) (catalog∘nextCall) (catalog∘nextCall) (fun a=>by
      simp only [Function.comp_apply,attach_tag_next,attach_tag_catalog]) get (fuel+1) s _)

theorem priced_effective_private_row_is_native_tagged_row
    (ban : Finset Offer) (tag : HostEdge g)
    (x : ScopeKeys g os B ban T→ℝ)
    (choose : EffectiveScopedBase g os B ban→T)
    (c : Call Unit g (trimOffers os ban) B) (terminal : Set (List (OfferType (trimOffers os ban))))
    (k : ℕ) (t : ℝ) :
    privateRowPass (retainedSideCatalog terminal (attachCallTag tag c)) k t
      (fun a=>x (taggedAttachmentScopeEmbedding ban (a,choose (.inr (tag,unitAddressOfTagged a))))) ↔
    privateRowPass (retainedSideCatalog terminal c) k t
      (effectivePrivateArray ban tag (fun a=>x (a,choose a))) := by
  rw [tagged_retained_row_pass_iff_unit]
  have hGet : ((fun a=>x (taggedAttachmentScopeEmbedding ban
        (a,choose (.inr (tag,unitAddressOfTagged a))))) ∘ attachAddressTag tag)=
      effectivePrivateArray ban tag (fun a=>x (a,choose a)) := by
    funext a
    change x (.inr (tag,unitAddressOfTagged (attachAddressTag tag a)),
      choose (.inr (tag,unitAddressOfTagged (attachAddressTag tag a))))=x (.inr (tag,a),choose (.inr (tag,a)))
    rw [tag_unitAddress_exact]
  rw [hGet]

end
end JSP960.TrueFourCycle

