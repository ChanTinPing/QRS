module

public import TrueFourCycleNativeOpenNamedCoverReplay
public import TrueFourCycleNativeOpenBraceFiniteLength
@[expose] public section

/-! In a nonzero raw or routed open-core brace, the first (full
polarization) root is one of the two rim spokes. A closure call cannot
share the selected effective pivot with either of those two spokes. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B d L : ℕ}

set_option maxHeartbeats 9000000 in
theorem open_brace_zero_when_first_is_closure
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i) (hL : 3≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hNamed : ∀ T∈os,T∈ban↔∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (e : HostEdge g) (he : e.val=conePathClosure xs) (tag : Root)
    (hR₀ : r 0=rootCall tag {e})
    (hOther : ∀ j≠0,∃ b : Bool,
      (physicalCall (r j)).focus={coneSpoke v xs (if b then 0 else Fin.last L)})
    (hSup : ∀ j,supportedFocus (r j)) :
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    activePassiveBrace i (f 0) (f 1) (f 2) (ordinalMasterTape num x)=0 := by
  classical
  intro f
  by_contra hn
  obtain ⟨j,hj,⟨Z₀,_⟩,⟨Z₁,_⟩⟩ :=
    actual_three_root_brace_has_two_scoped_active_routes ban x num i q r t hn
  obtain ⟨b,hB⟩ := hOther j hj
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let P := actualPresentation Root g os B hinit
  have hGeom : RoutedConePort P b v xs (fun k=>(τ k).val) (r j) (if b then 0 else Fin.last L) :=
    .endpoint _ hB
  have hRP := Z₀.route
  change PairedPivotPath (cat∘next) key (num.symm i) q
    (masterScoreSelector x Z₀.sx∘key) (masterScoreSelector x Z₀.sy∘key) (t 0) (cat (.inl (r 0))) Z₀.path at hRP
  have hCat : cat (.inl (r 0)) = cat (.inl (rootCall tag {e})) :=
    congrArg (fun c : Call Root g os B => cat (.inl c)) hR₀
  rw [hCat] at hRP
  exact actual_endpoint_and_closure_cannot_share_effective_pivot hinit ban v xs hv (by omega)
    τ hτ hNamed e he tag q q (t 0) (t j) _ _ _ _ (num.symm i) Z₀.path Z₁.path
    b (r j) (if b then 0 else Fin.last L) hGeom (hSup j) hRP Z₁.route

end
end JSP960.TrueFourCycle
