module

public import TrueFourCycleNativeInitialLegNamedAdmission
public import TrueFourCycleNativePrivateRouteDecode
@[expose] public section

/-! The private part of the same legal chart comes from just
one active leg. Its full word reconstructs all sites; the one
unpaid private pivot is omitted and the remaining marks are
monotone in their known reversed address depths. -/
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
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 3900000 in
theorem fixed_initial_private_original_rows_and_order
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (τ : Fin L→OfferType os) (dir : Bool)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (Z : InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ dir x (.inr (e,y)))
    (q : ℕ) (hDep : Z.depth≤q+1) (hCap : Z.depth+q≤B) :
    let X : EffectiveScopedBase g os B ban→ℝ := fun v=>x (v,Z.sx v)
    let W := routedPrivateMembers ban Z.path
    let keep : Finset (Fin W.length) := Finset.univ.filter (fun i=>W[i].2≠y)
    let a (j : keep) := W[j.val].2
    let ter := solePrivateTerminal ban e y
    W=decodePrivateRoute e (rootCall (L:=B) () {e}) (routedPrivateWord ban Z.path) ∧
    (Finset.univ \ keep).card=1 ∧
    Function.Injective (fun j=>(callStem (nextCall (a j))).length) ∧
    (∀ j : keep,
      let b := a j
      let tag := attachCallTag e (nextCall b)
      b∈catalog b.1 ∧ supportedFocus b.1 ∧ 0<(callStem tag).length ∧
      tag.history.back.length+q≤B ∧ callStem tag<+:ter e ∧
      privateRowPass (retainedSideCatalog {ter e} tag) q (X (.inr (e,b)))
        (fun r=>x (taggedAttachmentScopeEmbedding ban
          (r,Z.sx (.inr (r.1.root,unitAddressOfTagged r)))))) ∧
    ∀ i j : keep,X (.inr (e,a i))<X (.inr (e,a j)) → (callStem (a j).1).length<(callStem (a i).1).length := by
  classical
  intro X W keep a ter
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  have hK : Z.depth≤B := by omega
  have hDecode := actual_named_route_private_suffix_decodes_from_tag_and_word hw ban Z.depth hK
    Z.root Z.focus Z.cutoff _ _ e y Z.path Z.route
  have hP := actual_private_paid_portfolio_on_fixed_bank ban hw x Z.sx Z.sy e y Z.agree q Z.depth
    hDep hCap Z.root Z.focus Z.cutoff Z.path Z.raw₁ Z.raw₂ Z.route
  refine ⟨hDecode,hP.1,hP.2.1,hP.2.2,?_⟩
  intro i j ht
  have hC : IsPrivateStemChain e [] W := named_start_private_suffix_has_full_stem_chain
    hw ban Z.depth hK Z.root Z.focus Z.cutoff _ _ e y Z.path Z.route
  have he (i : keep) : W[i.val].1=e :=
    (private_stem_chain_mem e [] W hC _ (List.getElem_mem i.val.isLt)).1
  have hM (i : keep) : Sum.inr (e,a i)∈Z.path := by
    apply (mem_routedPrivateMembers ban Z.path _).mp
    have h : (e,a i)=W[i.val] := Prod.ext (he i).symm rfl
    exact h.symm ▸ List.getElem_mem i.val.isLt
  have hn (i : keep) : a i≠y := (Finset.mem_filter.mp (show i.val∈Finset.univ.filter
    (fun j : Fin W.length=>W[j].2≠y) from i.property)).2
  let Y : EffectiveScopedBase g os B ban→ℝ := fun z=>x (z,Z.sy z)
  exact actual_paid_private_clock_order_reverses_literal_address_depth hw ban Z.depth hK Z.root Z.focus
    Z.cutoff X Y e y Z.path Z.route (a i) (a j) (hM i) (hM j) (hn i) (hn j) ht

end
end JSP960.TrueFourCycle

