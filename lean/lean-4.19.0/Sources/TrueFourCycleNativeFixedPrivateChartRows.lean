module

public import TrueFourCycleNativeInitialRosterAnneal
@[expose] public section

/-! Canonical all-fresh terminal words. Before any physical
search, the sole private attachment is named and its one
pivotal word is reserved. Every paid private child then
admits its retained positive row on the fixed tagged tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def solePrivateTerminal (ban : Finset Offer)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B) :
    HostEdge g→List (OfferType (trimOffers os ban)) := by
  classical
  exact fun z=>if z=e then addressGateWord y else []

theorem sole_private_terminal_reserves_mark (ban : Finset Offer)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B) :
    ∀ f b,(.inr (e,y) : EffectiveScopedBase g os B ban)=.inr (f,b) →
      addressGateWord b<+:solePrivateTerminal ban e y f := by
  intro f b h
  have hP := Sum.inr.inj h
  have hF : e=f := congrArg Prod.fst hP
  have hB : y=b := congrArg Prod.snd hP
  subst f
  subst b
  simp [solePrivateTerminal]

set_option maxHeartbeats 4100000 in
theorem actual_private_paid_portfolio_on_fixed_bank
    {Rep : Type*} (ban : Finset Offer)
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (x : ScopeKeys g os B ban Rep→ℝ) (sx sy : EffectiveScopedBase g os B ban→Rep)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (hAg : ∀ u,u≠.inr (e,y) → sx u=sy u)
    (q d : ℕ) (hDep : d≤q+1) (hCap : d+q≤B)
    (c : Call Root g os B) (hc : supportedFocus c) (t : ℝ)
    (path : List (RealRoutedEffectiveAddress Root g os ban B)) :
    let key := realRoutedEffectiveKey (Root:=Root) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let X : EffectiveScopedBase g os B ban→ℝ := fun v=>x (v,sx v)
    let Y : EffectiveScopedBase g os B ban→ℝ := fun v=>x (v,sy v)
    let W := routedPrivateMembers ban path
    let keep : Finset (Fin W.length) := Finset.univ.filter (fun i=>W[i].2≠y)
    let a (j : keep) := W[j.val].2
    let ter := solePrivateTerminal ban e y
    ¬RawReach (X∘key) cat next d (.inl c) t →
    ¬RawReach (Y∘key) cat next d (.inl c) t →
    PairedPivotPath (cat∘next) key (.inr (e,y)) d (X∘key) (Y∘key) t (cat (.inl c)) path →
    (Finset.univ \ keep).card=1 ∧
    Function.Injective (fun j=>(callStem (nextCall (a j))).length) ∧
    ∀ j : keep,
      let b := a j
      let tag := attachCallTag e (nextCall b)
      b∈catalog b.1 ∧ supportedFocus b.1 ∧
      0<(callStem tag).length ∧ tag.history.back.length+q≤B ∧ callStem tag<+:ter e ∧
      privateRowPass (retainedSideCatalog {ter e} tag) q (X (.inr (e,b)))
        (fun r=>x (taggedAttachmentScopeEmbedding ban
          (r,sx (.inr (r.1.root,unitAddressOfTagged r))))) := by
  classical
  intro key cat next X Y W keep a ter hX hY hPath
  have hData := actual_routed_private_child_row_portfolio hw ban d q hDep hCap c hc t X Y e y path hX hY hPath
  refine ⟨hData.1,hData.2.1,?_⟩
  intro j
  have hD := hData.2.2 j
  have hTerm : ter e=addressGateWord y := by simp [ter,solePrivateTerminal]
  refine ⟨hD.1,hD.2.1,hD.2.2.1,hD.2.2.2.1,hTerm.symm ▸ hD.2.2.2.2.1,?_⟩
  apply actual_paid_unit_row_in_fixed_tagged_hybrid ban x sx sy (.inr (e,y)) hAg e (nextCall (a j))
    ter (sole_private_terminal_reserves_mark ban e y) q hD.2.2.2.1
  obtain ⟨b,hB⟩ := hD.2.2.2.2.2.2
  refine ⟨b,?_⟩
  rw [hTerm]
  cases b <;> simpa [X,Y] using! hB

end
end JSP960.TrueFourCycle

