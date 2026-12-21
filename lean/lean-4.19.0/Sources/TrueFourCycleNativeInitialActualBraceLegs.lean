module

public import TrueFourCycleNativeInitialHybridSelectors
@[expose] public section

/-! Actual nonzero open-link telescope terms necessarily have
the two endpoint legs. The third seed resource really is the
separate closure branch, even on a non-induced preplant.
The two signs only swap the original selectors and hence give
four fixed master orientations in the downstream cover. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}

set_option maxHeartbeats 7500000 in
theorem actual_open_link_nonzero_brace_refines_to_the_two_endpoint_legs
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d) (q : ℕ)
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
    ∃ (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x (num.symm i))
      (swap₀ swap₁ : Bool),
      (leg true).sx=scopedFullSelector num i swap₀ ∧
      (leg true).sy=scopedFullSelector num i (!swap₀) ∧
      (leg false).sx=scopedPrefixSelector num (if swap₁ then i.val else i.val+1) ∧
      (leg false).sy=scopedPrefixSelector num (if swap₁ then i.val+1 else i.val) ∧
      (∀ b,(leg b).depth=q) ∧
      ∀ j,(physicalCall (leg j).root).focus={coneSpoke v vs (if j then 0 else Fin.last L)} := by
  classical
  intro a b c setClock cat next hSafeA hSafeB hNon
  let z := ordinalMasterTape num x
  let base := hybrid z d
  let conv := hybrid (pointSwap i z) d
  let plus := hybrid z (i.val+1)
  let minus := hybrid z i.val
  let F := routedBraceScore ban num q a t₀
  let G := routedBraceScore ban num q b t₁
  let H := routedBraceScore ban num q c t₂
  have hA : F base≠F conv := by
    intro h
    apply hNon
    unfold activePassiveBrace leftDiff
    change ((F base-F conv)*_) = 0
    rw [h,sub_self,zero_mul]
  have hB : G plus≠G minus ∨ H plus≠H minus := by
    by_contra! h
    apply hNon
    unfold activePassiveBrace pivotDiff
    change _ * ((G plus-G minus)*H plus+G minus*(H plus-H minus))=0
    rw [h.1,h.2,sub_self,sub_self,zero_mul,mul_zero,add_zero,mul_zero]
  have hGeomA : RoutedConePort (actualPresentation Root g os B hinit) true v vs
      (fun j=>(τ j).val) a 0 := by
    apply RoutedConePort.endpoint
    change (physicalCall a).focus={coneSpoke v vs 0}
    simp [a,physicalCall,physicalFocus,rootCall,hE₀]
  have hGeomB : RoutedConePort (actualPresentation Root g os B hinit) false v vs
      (fun j=>(τ j).val) b (Fin.last L) := by
    apply RoutedConePort.endpoint
    change (physicalCall b).focus={coneSpoke v vs (Fin.last L)}
    simp [b,physicalCall,physicalFocus,rootCall,hE₁]
  have hSupA : supportedFocus a := by
    change ({e₀}:Finset (HostEdge g)).card≤1
    simp
  have hSupB : supportedFocus b := by
    change ({e₁}:Finset (HostEdge g)).card≤1
    simp
  have hNotClosure : H plus=H minus := by
    by_cases hC : H plus=H minus
    · exact hC
    exfalso
    obtain ⟨p,sA,hPA⟩ := routed_bool_flip_supplies_active_leg ban num i q a t₀ base conv
      (fun j=>full_hybrid_only_pivot_swapped i j z) (fun h=>hA (congrArg pathBoolWeight h))
    obtain ⟨r,sC,hPC⟩ := routed_bool_flip_supplies_active_leg ban num i q c t₂ plus minus
      (fun j=>adjacent_hybrids_agree_off_pivot i j z) (fun h=>hC (congrArg pathBoolWeight h))
    exact actual_endpoint_and_closure_cannot_share_effective_pivot hinit ban v vs hv hLength
      τ hτ hBan e₂ hE₂ r₂ q q t₂ t₀ _ _ _ _ (num.symm i) r p true a 0 hGeomA hSupA hPC hPA
  have hG : G plus≠G minus := hB.resolve_right (fun h=>h hNotClosure)
  have hF₀ : base=(fun j=>x (num.symm j,scopedFullSelector num i false (num.symm j))) :=
    funext (ordinal_telescope_full_original_lane num x i)
  have hF₁ : conv=(fun j=>x (num.symm j,scopedFullSelector num i true (num.symm j))) :=
    funext (ordinal_telescope_full_swapped_lane num x i)
  have hP₀ : plus=(fun j=>x (num.symm j,scopedPrefixSelector num (i.val+1) (num.symm j))) :=
    funext (ordinal_telescope_prefix_lane num x (i.val+1))
  have hP₁ : minus=(fun j=>x (num.symm j,scopedPrefixSelector num i.val (num.symm j))) :=
    funext (ordinal_telescope_prefix_lane num x i.val)
  have hFlpA : routedBraceBit ban num q a t₀ base≠routedBraceBit ban num q a t₀ conv :=
    fun h=>hA (congrArg pathBoolWeight h)
  have hFlpB : routedBraceBit ban num q b t₁ plus≠routedBraceBit ban num q b t₁ minus :=
    fun h=>hG (congrArg pathBoolWeight h)
  rw [hF₀,hF₁] at hFlpA
  rw [hP₀,hP₁] at hFlpB
  have hNeg (s : EffectiveScopedBase g os B ban→Bool) :
      (fun j : Fin d=>x (num.symm j,s (num.symm j)))∘num∘realRoutedEffectiveKey (Root:=Root) ban =
      setClock s := by
    funext j
    simp [setClock]
  obtain ⟨a',swap₀,hAx,hAy,hAd,hAc,_,_⟩ := actual_initial_active_leg_from_fixed_scoped_flip hinit ban
    v vs τ true x num i (scopedFullSelector num i false) (scopedFullSelector num i true)
    (scoped_full_selectors_agree_off_current_pivot num i) q a 0 t₀ hGeomA hSupA
    (by rw [hNeg]; exact hSafeA _) (by rw [hNeg]; exact hSafeA _) hFlpA
  obtain ⟨b',swap₁,hBx,hBy,hBd,hBc,_,_⟩ := actual_initial_active_leg_from_fixed_scoped_flip hinit ban
    v vs τ false x num i (scopedPrefixSelector num (i.val+1)) (scopedPrefixSelector num i.val)
    (scoped_prefix_selectors_agree_off_current_pivot num i) q b (Fin.last L) t₁ hGeomB hSupB
    (by rw [hNeg]; exact hSafeB _) (by rw [hNeg]; exact hSafeB _) hFlpB
  let leg (z : Bool) : InitialActiveLinkLeg hinit ban v vs τ z x (num.symm i) :=
    Bool.rec b' a' z
  refine ⟨leg,swap₀,swap₁,?_,?_,?_,?_,?_,?_⟩
  · cases swap₀ <;> exact hAx
  · cases swap₀ <;> exact hAy
  · cases swap₁ <;> exact hBx
  · cases swap₁ <;> exact hBy
  · intro j
    cases j
    · exact hBd
    · exact hAd
  · intro j
    cases j
    · change (physicalCall b'.root).focus={coneSpoke v vs (Fin.last L)}
      rw [hBc]
      simp [b,physicalCall,physicalFocus,rootCall,hE₁]
    · change (physicalCall a'.root).focus={coneSpoke v vs 0}
      rw [hAc]
      simp [a,physicalCall,physicalFocus,rootCall,hE₀]

end
end JSP960.TrueFourCycle

