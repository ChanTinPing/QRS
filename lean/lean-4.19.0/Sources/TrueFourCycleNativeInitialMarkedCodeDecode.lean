module

public import TrueFourCycleNativeInitialFixedHostCodeCount
@[expose] public section

/-! A raw active brace selects one effective clock code, with
its original ordinal recovered from that code alone. This
justifies summing over all marked pivots and their words,
rather than multiplying a chart upper bound by their count. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def decodeInitialPivotType (ban : Finset Offer) (v : ℕ) (vs : Fin (L+1)↪ℕ) (k : ℕ)
    (τ : Fin L→OfferType os) (code : EffectiveInitialMarkedCodes g os B ban v vs k) :
    Option (EffectiveScopedBase g os B ban) :=
  match code.2.2 with
  | .inl i => some (.inl (τ i))
  | .inr z => (decodePrivateRoute z.1.val (rootCall (L:=B) () {z.1.val}) z.2.val).getLast?.map Sum.inr

theorem actual_private_root_chart_code_has_correct_mark
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (dir : Bool)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (Z : InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ dir x (.inr (e,y)))
    (hCap : Z.depth≤B)
    (swaps : Bool×Bool)
    (P : namedLinePortfolio (actualDirectionalHostTags (g:=g) v vs)) :
    let k := (routedPrivateWord ban Z.path).length
    ∃ code : EffectiveInitialMarkedCodes g os B ban v vs k,
      code.1=swaps ∧ code.2.1=P ∧
      decodeInitialPivotType ban v vs k τ code=some (.inr (e,y)) := by
  classical
  intro k
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  have hE : e.val∈conePathCore v vs := actual_private_pivot_attachment_in_preplanted_core hinit ban
    v vs hv dir τ hτ hBan Z.depth Z.root Z.port Z.geometry Z.focus _ _ Z.cutoff e y Z.path Z.route
  let port : ExistingInitialLinkPort g v vs := ⟨e,hE⟩
  have hK : routedPrivateWord ban Z.path∈existingInitialLinkWords (os:=os) ban B e k :=
    named_start_private_word_is_actual_catalogue_word hw ban Z.depth Z.root Z.focus Z.cutoff
      _ _ e y Z.path Z.route hCap
  let words : ↥(existingInitialLinkWords (os:=os) ban B port.val k) := ⟨routedPrivateWord ban Z.path,hK⟩
  refine ⟨(swaps,P,.inr ⟨port,words⟩),rfl,rfl,?_⟩
  have hLast := shared_private_pivot_is_decoded_from_one_charged_word hw ban Z.depth hCap
    Z.root Z.focus Z.cutoff _ _ e y Z.path Z.route
  change (decodePrivateRoute e (rootCall (L:=B) () {e}) (routedPrivateWord ban Z.path)).getLast?.map
    Sum.inr=some (.inr (e,y))
  rw [hLast]
  rfl

theorem actual_named_root_chart_code_has_correct_mark
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (dir : Bool)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (y : OfferType os)
    (Z : InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ dir x (.inl y))
    (swaps : Bool×Bool) (P : namedLinePortfolio (actualDirectionalHostTags (g:=g) v vs)) :
    ∃ code : EffectiveInitialMarkedCodes g os B ban v vs 0,
      code.1=swaps ∧ code.2.1=P ∧ decodeInitialPivotType ban v vs 0 τ code=some (.inl y) := by
  obtain ⟨p,_,_,hP⟩ := routed_pivotal_link_visits_exact_required_named_interval
    hinit ban v vs hv dir τ hτ hBan Z.depth Z.root Z.port Z.geometry Z.focus
      _ _ Z.cutoff (.inl y) Z.path Z.route
  obtain ⟨j,hJ,_⟩ := hP
  exact ⟨(swaps,P,.inl j),rfl,rfl,congrArg (fun z : OfferType os=>
    some (.inl z : EffectiveScopedBase g os B ban)) hJ.symm⟩

end
end JSP960.TrueFourCycle

