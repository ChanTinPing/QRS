module

public import TrueFourCycleNativeInitialPrivateChargedCover
@[expose] public section

/-! Full raw-effective brace cover for the initially defective
open link. Every contributing marked term outside the common
raw cutoff is in the charged event of ONE actual decoded
chart, whose mark is literally the original pivot and whose
private length is bounded by the genuine branch depth. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}

set_option maxHeartbeats 8500000 in
theorem actual_effective_initial_raw_brace_charged_code_cover
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ) (hx : Function.Injective x) (hUnit : ∀ w,x w∈Icc (0:ℝ) 1)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d) (q : ℕ) (hRoom : q+q≤B)
    (e₀ e₁ e₂ : HostEdge g)
    (hE₀ : e₀.val=coneSpoke v vs 0)
    (hE₁ : e₁.val=coneSpoke v vs (Fin.last L))
    (hE₂ : e₂.val=conePathClosure vs)
    (r₀ r₁ r₂ : Root) (t₀ t₁ t₂ : ℝ) :
    let a : Call Root g os B := rootCall r₀ {e₀}
    let b : Call Root g os B := rootCall r₁ {e₁}
    let c : Call Root g os B := rootCall r₂ {e₂}
    let setClock (s : EffectiveScopedBase g os B ban→Bool)
        (z : RealRoutedEffectiveAddress Root g os ban B) :=
      x (realRoutedEffectiveKey ban z,s (realRoutedEffectiveKey ban z))
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    (∀ s,¬RawReach (setClock s) cat next q (.inl a) t₀) →
    (∀ s,¬RawReach (setClock s) cat next q (.inl b) t₁) →
    activePassiveBrace i (routedBraceScore ban num q a t₀) (routedBraceScore ban num q b t₁)
      (routedBraceScore ban num q c t₂) (ordinalMasterTape num x)≠0 →
    ∃ k : Fin (q+1),∃ code : EffectiveInitialMarkedCodes g os B ban v vs k.val,
      decodeInitialPivotType ban v vs k.val τ code=some (num.symm i) ∧
      x∈chargedInitialDecodedEvent ban v vs τ e₀ code num i q := by
  classical
  intro a b c setClock cat next hSafeA hSafeB hScore
  obtain ⟨leg,sw₀,sw₁,hx₀,_,hx₁,_,hDepth,hFocus⟩ :=
    actual_open_link_nonzero_brace_refines_to_the_two_endpoint_legs hinit ban v vs hv hLength τ hτ hBan
      x num i q e₀ e₁ e₂ hE₀ hE₁ hE₂ r₀ r₁ r₂ t₀ t₁ t₂ hSafeA hSafeB hScore
  obtain ⟨S,dir,o,tag,hKeep,hO,hTag,hPhys⟩ :=
    actual_initial_endpoint_seam_certificate hinit ban v vs hv τ hτ hBan x (num.symm i) leg hFocus
  have hDep (b : Bool) : (leg b).depth≤q+1 := (hDepth b).le.trans (by omega)
  have hCap : (leg true).depth+q≤B := by rwa [hDepth]
  have hCap₀ : (leg true).depth≤B := by omega
  have hCap₁ : q≤B := by omega
  let W := encodeActualNamedSeam v vs S dir tag hPhys
  let A := leg true
  let sw : Bool×Bool := (sw₀,sw₁)
  generalize hM : num.symm i=target at leg
  cases target with
  | inl y =>
    obtain ⟨p,_,_,hEnd⟩ := routed_pivotal_link_visits_exact_required_named_interval hinit ban
      v vs hv true τ hτ hBan (leg true).depth (leg true).root (leg true).port
      (leg true).geometry (leg true).focus _ _ (leg true).cutoff (.inl y) (leg true).path (leg true).route
    obtain ⟨j,hY,_⟩ := hEnd
    subst y
    let code : EffectiveInitialMarkedCodes g os B ban v vs 0 := (sw,W,.inl j)
    refine ⟨⟨0,by omega⟩,code,?_,?_⟩
    · rfl
    · exact actual_named_pivot_in_its_charged_decoded_code hinit ban v vs hv τ hτ hBan x hx hUnit
        j num i leg q hDep hCap₁ S dir o hKeep
        (fun u=>⟨(hO u).1,(hO u).2.1,fun h=> (hO u).2.2 (congrArg Sum.inl h)⟩)
        tag hTag hPhys sw e₀ (by
          intro b
          cases b
          · exact hx₁
          · exact hx₀)
  | inr u =>
    obtain ⟨e,y⟩ := u
    let A := leg true
    let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
    have he : e.val∈conePathCore v vs := actual_private_pivot_attachment_in_preplanted_core hinit ban
      v vs hv true τ hτ hBan A.depth A.root A.port A.geometry A.focus _ _ A.cutoff e y A.path A.route
    let port : ExistingInitialLinkPort g v vs := ⟨e,he⟩
    let w := routedPrivateWord ban A.path
    have hW : w∈existingInitialLinkWords (os:=os) ban B e w.length :=
      named_start_private_word_is_actual_catalogue_word hw ban A.depth A.root A.focus A.cutoff
        _ _ e y A.path A.route hCap₀
    have hLen : w.length≤q := (length_routedPrivateWord_le_path ban A.path).trans
      ((paired_pivot_path_length_le_depth _ _ _ A.depth _ _ _ _ _ A.route).trans (hDepth true).le)
    let words : ↥(existingInitialLinkWords (os:=os) ban B e w.length) := ⟨w,hW⟩
    let code : EffectiveInitialMarkedCodes g os B ban v vs w.length :=
      (sw,W,.inr ⟨port,words⟩)
    refine ⟨⟨w.length,by omega⟩,code,?_,?_⟩
    · have hLast := shared_private_pivot_is_decoded_from_one_charged_word hw ban A.depth hCap₀
        A.root A.focus A.cutoff _ _ e y A.path A.route
      change (decodePrivateRoute e (rootCall (L:=B) () {e}) w).getLast?.map Sum.inr=some (.inr (e,y))
      rw [hLast]
      rfl
    · exact actual_private_pivot_in_its_charged_decoded_code hinit ban v vs hv τ hτ hBan
        x hx hUnit port y num i leg q hDep hCap S dir o hKeep hO tag hTag hPhys sw e₀ words rfl (by
          intro b
          cases b
          · exact hx₁
          · exact hx₀)

end
end JSP960.TrueFourCycle

