module

public import TrueFourCycleNativeLateDeclaredPaths
public import TrueFourCycleNativeInitialActualBraceLegs
@[expose] public section

/-! For an actual nonzero routed brace, retain exactly two active
physical-address ancestral blocks, with each selector and polarity
recovered from the original master tape. The third root need not
be assigned a positive ancestry. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}

def declaredScoredLane
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (pivot : EffectiveScopedBase g os B ban) (depth fuel : ℕ)
    (l r : EffectiveScopedBase g os B ban→ℝ)
    (c : Call Root g os B) (t : ℝ) : Prop :=
  let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let kind := logicalMarkerOf (Root:=Root) seed ban
  let L := l∘kind
  let R := r∘kind
  ∃ (M : DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed depth)
    (w : List (Address Root g os B)) (u v : ℝ) (swap : Bool),
    let left := if swap then R else L
    let right := if swap then L else R
    M.start=c ∧ M.actions=pivotalActions nextCall c w ∧
    pivotalLast nextCall c left right t w=some (M.last,M.pivot,u,v) ∧
    kind M.pivot=pivot ∧ M.pivot.2=rawMarkerOf ban pivot ∧ v<u ∧
    (∀ m∈pivotalPaidSteps nextCall c left right t w,
      Action.invoke m.1 m.2.1∈M.actions ∧
      kind m.2.1≠pivot ∧ m.2.2.2<m.2.2.1 ∧
      L m.2.1=R m.2.1 ∧ m.2.2.2=L m.2.1 ∧
      ((timed L cat nextCall fuel (nextCall m.2.1) (L m.2.1)).2=true ∧
       (timed R cat nextCall fuel (nextCall m.2.1) (R m.2.1)).2=false ∨
       (timed L cat nextCall fuel (nextCall m.2.1) (L m.2.1)).2=false ∧
       (timed R cat nextCall fuel (nextCall m.2.1) (R m.2.1)).2=true))

def masterScoreSelector {Q : Type*} (x : Q×Bool→ℝ) (s : Q→Bool) : Q→ℝ :=
  fun z=>x (z,s z)

theorem routed_declared_lane_from_ordinal_flip
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (seen : Finset ℕ) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (s t : EffectiveScopedBase g os B ban→Bool) (hSame : ∀ z,z≠num.symm i → s z=t z)
    (q : ℕ) (hCap : q≤B) (c : Call Root g os B) (hFocus : (physicalCall c).focus⊆seed)
    (hStart : c.history.back=[]) (hSup : supportedFocus c) (u : ℝ) :
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let l := masterScoreSelector x s
    let r := masterScoreSelector x t
    (∀ j : EffectiveScopedBase g os B ban→Bool,
      ¬RawReach (masterScoreSelector x j∘key) cat next q (.inl c) u) →
    routedBraceScore ban num q c u (l∘num.symm)≠routedBraceScore ban num q c u (r∘num.symm) →
    declaredScoredLane hinit seed ban (num.symm i) q q l r c u := by
  intro cat next key l r hRaw hFlip
  have hEq (m : EffectiveScopedBase g os B ban→ℝ) : (m∘num.symm)∘num∘key=m∘key := by
    funext o
    simp
  have hB :
      (timed (l∘key) cat next q (.inl c) u).2≠(timed (r∘key) cat next q (.inl c) u).2 := by
    unfold routedBraceScore routedBraceBit at hFlip
    change pathBoolWeight ((timed ((l∘num.symm)∘num∘key) cat next q (.inl c) u).2)≠
      pathBoolWeight ((timed ((r∘num.symm)∘num∘key) cat next q (.inl c) u).2) at hFlip
    rw [hEq,hEq] at hFlip
    exact fun h=>hFlip (congrArg pathBoolWeight h)
  exact routed_effective_flip_has_priced_declared_marker hinit seed ban seen hAll hBan (num.symm i)
    q q le_rfl l r (fun z hz=>congrArg (fun d=>x (z,d)) (hSame z hz)) u c hFocus hStart hCap
    hSup (hRaw s) (hRaw t) hB

set_option maxHeartbeats 4400000 in
theorem nonzero_actual_open_link_guarded_brace_has_paired_priced_physical_lanes
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hNamed : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (hAll : within (conePathVertices v vs) g.toFinset=conePathCore v vs)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆conePathCore v vs)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d) (q : ℕ) (hCap : q≤B)
    (e₀ e₁ e₂ : HostEdge g)
    (hE₀ : e₀.val=coneSpoke v vs 0)
    (hE₁ : e₁.val=coneSpoke v vs (Fin.last L))
    (hE₂ : e₂.val=conePathClosure vs)
    (r₀ r₁ r₂ : Root) (t₀ t₁ t₂ : ℝ) :
    let a : Call Root g os B := rootCall r₀ {e₀}
    let b : Call Root g os B := rootCall r₁ {e₁}
    let c : Call Root g os B := rootCall r₂ {e₂}
    let ch := masterScoreSelector x
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    (∀ s,¬RawReach (ch s∘key) cat next q (.inl a) t₀) →
    (∀ s,¬RawReach (ch s∘key) cat next q (.inl b) t₁) →
    activePassiveBrace i (routedBraceScore ban num q a t₀) (routedBraceScore ban num q b t₁)
      (routedBraceScore ban num q c t₂) (ordinalMasterTape num x)≠0 →
    declaredScoredLane hinit (conePathCore v vs) ban (num.symm i) q q
      (ch (scopedFullSelector num i false)) (ch (scopedFullSelector num i true)) a t₀ ∧
    declaredScoredLane hinit (conePathCore v vs) ban (num.symm i) q q
      (ch (scopedPrefixSelector num (i.val+1))) (ch (scopedPrefixSelector num i.val)) b t₁ := by
  classical
  intro a b c ch cat next key hA hB hNon
  let base := hybrid (ordinalMasterTape num x) d
  let swap := hybrid (pointSwap i (ordinalMasterTape num x)) d
  let plus := hybrid (ordinalMasterTape num x) (i.val+1)
  let minus := hybrid (ordinalMasterTape num x) i.val
  let F := routedBraceScore ban num q a t₀
  let G := routedBraceScore ban num q b t₁
  let H := routedBraceScore ban num q c t₂
  have hF : F base≠F swap := by
    intro h
    apply hNon
    unfold activePassiveBrace leftDiff
    change ((F base-F swap)*_) = 0
    rw [h,sub_self,zero_mul]
  have hGeom : RoutedConePort (actualPresentation Root g os B hinit) true v vs
      (fun j=>(τ j).val) a 0 := by
    apply RoutedConePort.endpoint
    change (physicalCall a).focus={coneSpoke v vs 0}
    simp [a,physicalCall,physicalFocus,rootCall,hE₀]
  have hSup₀ : supportedFocus a := by change ({e₀}:Finset (HostEdge g)).card≤1; simp
  have hSup₁ : supportedFocus b := by change ({e₁}:Finset (HostEdge g)).card≤1; simp
  have hG : G plus≠G minus := by
    intro h
    have hH : H plus=H minus := by
      by_contra hh
      obtain ⟨l,_,hl⟩ := routed_bool_flip_supplies_active_leg ban num i q a t₀ base swap
        (fun j=>full_hybrid_only_pivot_swapped i j (ordinalMasterTape num x))
        (fun h=>hF (congrArg pathBoolWeight h))
      obtain ⟨r,_,hr⟩ := routed_bool_flip_supplies_active_leg ban num i q c t₂ plus minus
        (fun j=>adjacent_hybrids_agree_off_pivot i j (ordinalMasterTape num x))
        (fun h=>hh (congrArg pathBoolWeight h))
      exact actual_endpoint_and_closure_cannot_share_effective_pivot hinit ban v vs hv hLength
        τ hτ hNamed e₂ hE₂ r₂ q q t₂ t₀ _ _ _ _ (num.symm i) r l true a 0 hGeom hSup₀ hr hl
    apply hNon
    unfold activePassiveBrace pivotDiff
    change _ * ((G plus-G minus)*H plus+G minus*(H plus-H minus))=0
    rw [h,hH,sub_self,sub_self,zero_mul,mul_zero,add_zero,mul_zero]
  have hA₀ : base=ch (scopedFullSelector num i false)∘num.symm :=
    funext (ordinal_telescope_full_original_lane num x i)
  have hA₁ : swap=ch (scopedFullSelector num i true)∘num.symm :=
    funext (ordinal_telescope_full_swapped_lane num x i)
  have hB₀ : plus=ch (scopedPrefixSelector num (i.val+1))∘num.symm :=
    funext (ordinal_telescope_prefix_lane num x (i.val+1))
  have hB₁ : minus=ch (scopedPrefixSelector num i.val)∘num.symm :=
    funext (ordinal_telescope_prefix_lane num x i.val)
  have hSpoke (j : Fin (L+1)) : coneSpoke v vs j ∈ conePathCore v vs :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have hFA : (physicalCall a).focus⊆conePathCore v vs := by
    simpa [a,physicalCall,physicalFocus,rootCall,hE₀] using hSpoke 0
  have hFB : (physicalCall b).focus⊆conePathCore v vs := by
    simpa [b,physicalCall,physicalFocus,rootCall,hE₁] using hSpoke (Fin.last L)
  exact ⟨routed_declared_lane_from_ordinal_flip hinit _ ban _ hAll hBan num i x _ _
      (scoped_full_selectors_agree_off_current_pivot num i) q hCap a hFA rfl hSup₀ t₀
      hA (hA₀ ▸ hA₁ ▸ hF),
    routed_declared_lane_from_ordinal_flip hinit _ ban _ hAll hBan num i x _ _
      (scoped_prefix_selectors_agree_off_current_pivot num i) q hCap b hFB rfl hSup₁ t₁
      hB (hB₀ ▸ hB₁ ▸ hG)⟩

end
end JSP960.TrueFourCycle
