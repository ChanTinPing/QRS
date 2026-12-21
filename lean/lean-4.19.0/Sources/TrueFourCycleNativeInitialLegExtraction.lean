module

public import TrueFourCycleNativeInitialNamedChartMembership
@[expose] public section

/-! Package a routed raw telescope flip into an actual active
leg, preserving its literal X/Y selectors. There are exactly
two possible orientations of this pair. In particular extracting
the positive route does not introduce a new independent bank. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L d : ℕ}

set_option maxHeartbeats 4300000 in
theorem actual_initial_active_leg_from_fixed_scoped_flip
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (τ : Fin L→OfferType os) (dir : Bool)
    (x : ScopeKeys g os B ban Rep→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (sx sy : EffectiveScopedBase g os B ban→Rep)
    (hAg : ∀ a,a≠num.symm i → sx a=sy a)
    (q : ℕ) (c : Call Root g os B) (p : Fin (L+1)) (t : ℝ)
    (hc : RoutedConePort (actualPresentation Root g os B hinit) dir v vs (fun j=>(τ j).val) c p)
    (hS : supportedFocus c) :
    let pt₁ (a : Fin d) := x (num.symm a,sx (num.symm a))
    let pt₂ (a : Fin d) := x (num.symm a,sy (num.symm a))
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    ¬RawReach (pt₁∘num∘key) cat next q (.inl c) t →
    ¬RawReach (pt₂∘num∘key) cat next q (.inl c) t →
    routedBraceBit ban num q c t pt₁≠routedBraceBit ban num q c t pt₂ →
    ∃ (Z : InitialActiveLinkLeg hinit ban v vs τ dir x (num.symm i)) (swap : Bool),
      Z.sx=(if swap then sy else sx) ∧ Z.sy=(if swap then sx else sy) ∧
      Z.depth=q ∧ Z.root=c ∧ Z.port=p ∧ Z.cutoff=t := by
  classical
  intro pt₁ pt₂ key cat next h₁ h₂ hFlip
  have hPA (j : Fin d) (hj : j≠i) : pt₁ j=pt₂ j := by
    simp only [pt₁,pt₂,hAg _ (fun he=>hj (num.symm.injective he))]
  obtain ⟨path,swap,h⟩ := routed_bool_flip_supplies_active_leg ban num i q c t
    pt₁ pt₂ hPA hFlip
  let f₁ : RealRoutedEffectiveAddress Root g os ban B→ℝ := fun a=>x (key a,sx (key a))
  let f₂ : RealRoutedEffectiveAddress Root g os ban B→ℝ := fun a=>x (key a,sy (key a))
  have he₁ : pt₁∘num∘key=f₁ := by funext a; simp [pt₁,f₁]
  have he₂ : pt₂∘num∘key=f₂ := by funext a; simp [pt₂,f₂]
  rw [he₁] at h₁
  rw [he₂] at h₂
  change PairedPivotPath (cat∘next) key (num.symm i) q
    (if swap then pt₂∘num∘key else pt₁∘num∘key)
    (if swap then pt₁∘num∘key else pt₂∘num∘key) t (cat (.inl c)) path at h
  rw [he₁,he₂] at h
  cases swap with
  | false =>
    exact ⟨⟨sx,sy,hAg,q,c,p,hc,hS,t,path,h₁,h₂,h⟩,false,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | true =>
    exact ⟨⟨sy,sx,fun a hn=>(hAg a hn).symm,q,c,p,hc,hS,t,path,h₂,h₁,h⟩,true,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end JSP960.TrueFourCycle

