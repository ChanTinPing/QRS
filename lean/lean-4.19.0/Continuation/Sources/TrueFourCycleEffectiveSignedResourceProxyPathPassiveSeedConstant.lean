module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeCellTrimRelative
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeOppositeRole
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Actual
open scoped Classical
noncomputable section

/-- After fixing the opposite root for a seed, the physical passive
port is constant across every word in that fibre. This is what lets
the passive factor pass through the signed word sum. -/
theorem effective_proxy_native_cfg_passive_is_seed_role
    {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v : ℕ}
    {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}
    {T : Offer} (roots : Fin 3→{e // e∈faceEdges T}) (hInj : Function.Injective roots)
    (hValid : (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val)
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) :
    let ρ := nativeConeComparisonOrder (fun i=>(roots i).val) v xs
    y.e₀.val=(roots (ρ 0)).val ∧
      y.e₁.val=(roots (ρ 1)).val ∧ y.e₂.val=(roots (ρ 2)).val := by
  intro ρ
  have hVInj : Function.Injective (fun j=>(roots j).val) :=
    fun i j hij=>hInj (Subtype.ext hij)
  have hSeed (i : Fin 3) : (roots i).val∈conePathSeed v xs := by
    rw [←hValid.2.2.2.1]
    exact (roots i).2
  have hFirst : (roots 0).val=coneSpoke v xs 0 := hValid.2.2.2.2.2.1
  obtain ⟨h₀,h₁,h₂⟩ := native_cone_comparison_order_exact
    (fun i=>(roots i).val) v xs hVInj hSeed hFirst
  exact ⟨y.h0.trans h₀.symm,y.h1.trans h₁.symm,y.h2.trans h₂.symm⟩

#print axioms effective_proxy_native_cfg_passive_is_seed_role
end
end JSP960.TrueFourCycle
