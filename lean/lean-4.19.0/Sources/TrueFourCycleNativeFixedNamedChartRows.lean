module

public import TrueFourCycleNativeFixedTaggedAdmission
@[expose] public section

/-! The fixed direction of a paid named rotor determines its
two resources. Given the actual leg, its two retained rows on
the fixed master hybrid both pass. The sign chooses neither a
new master bank nor extra resource labels. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 3400000 in
theorem actual_named_mark_fixed_direction_two_tagged_rows
    {Rep : Type*} (ban : Finset Offer) (hw : ∀ T∈os.toFinset,Eligible g T)
    (x : ScopeKeys g os B ban Rep→ℝ) (sx sy : EffectiveScopedBase g os B ban→Rep)
    (target : EffectiveScopedBase g os B ban)
    (hAg : ∀ a,a≠target → sx a=sy a)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hPin : ∀ e a,target=.inr (e,a) → List.IsPrefix (addressGateWord a) (ter e))
    (q d : ℕ) (hDep : d≤q+1) (hCap : q≤B)
    (head : Call Root g os B) (hHead : supportedFocus head) (t : ℝ)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (a : Address Root g os B) (ha : Sum.inl a∈path)
    (hNot : (.inl a.2 : EffectiveScopedBase g os B ban)≠target)
    (e f : HostEdge g) (hFocus : (nextCall a).focus={e,f}) :
    let key := realRoutedEffectiveKey (Root:=Root) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let X : EffectiveScopedBase g os B ban→ℝ := fun v=>x (v,sx v)
    let Y : EffectiveScopedBase g os B ban→ℝ := fun v=>x (v,sy v)
    ¬RawReach (X∘key) cat next d (.inl head) t →
    ¬RawReach (Y∘key) cat next d (.inl head) t →
    PairedPivotPath (cat∘next) key target d (X∘key) (Y∘key) t (cat (.inl head)) path →
    ∀ z∈({e,f}:Finset (HostEdge g)),
      privateRowPass (retainedSideCatalog {ter z} (rootCall z {z})) q (X (.inl a.2))
        (fun r=>x (taggedAttachmentScopeEmbedding ban
          (r,sx (.inr (r.1.root,unitAddressOfTagged r))))) := by
  classical
  intro key cat next X Y hL hR hPath z hz
  let row (u : HostEdge g) := retainedSideCatalog {ter u} (rootCall (L:=B) () {u})
  have hRow (u : HostEdge g) : row u⊆catalog (rootCall (L:=B) () {u}) := retainedSideCatalog_subset _ _
  obtain ⟨u,v,b,_,hF,_,hU,hV⟩ := real_routed_named_path_mark_pays_two_original_singleton_rows hw ban
    d q hDep head hHead t X Y target path row hRow hL hR hPath a ha hNot
  have hZ : z∈({u,v}:Finset (HostEdge g)) := by rw [←hF,hFocus]; exact hz
  have hPaid : ∃ b : Bool,privateRowPass (row z) q (X (.inl a.2))
      (fun r=>x (.inr (z,r),(if b then sx else sy) (.inr (z,r)))) := by
    rcases Finset.mem_insert.mp hZ with rfl|hz
    · refine ⟨b,?_⟩
      cases b <;> simpa [X,Y] using hU
    · obtain rfl := Finset.mem_singleton.mp hz
      refine ⟨b,?_⟩
      cases b <;> simpa [X,Y] using hV
  exact actual_paid_unit_row_in_fixed_tagged_hybrid ban x sx sy target hAg z (rootCall () {z}) ter
    hPin q (by simpa [rootCall,History.empty] using hCap) (X (.inl a.2)) hPaid

end
end JSP960.TrueFourCycle

