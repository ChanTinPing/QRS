module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeOpenNamedCoverReplay
public import TrueFourCycleNativeInitialEffectiveLengthCap
public import TrueFourCycleNativeCleanStageNamedReplay
public import TrueFourCycleNativeDeclaredOpenReverse
public import TrueFourCycleNativeLateScopedActiveRoutes
public import TrueFourCycleNativeInitialClosureIsolation
@[expose] public section

/-! A nonzero routed open brace really demands every named gate.
The required marks can be recovered from the six specified actual
stages by their genuine invocations, rather than their eager reads. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} {g : Graph} {os : List Offer} {B d L : ℕ}

set_option maxHeartbeats 18500000 in
theorem nonzero_clean_open_brace_length_le_open_wedge
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hNamed : ∀ T∈os,T∈ban↔∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hF₀ : (physicalCall (r 0)).focus={coneSpoke v xs 0})
    (hF₁ : (physicalCall (r 1)).focus={coneSpoke v xs (Fin.last L)})
    (hSup₀ : supportedFocus (r 0)) (hSup₁ : supportedFocus (r 1))
    (e : HostEdge g) (he : e.val=conePathClosure xs) (tag : Root)
    (hR₂ : r 2=rootCall tag {e}) :
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    activePassiveBrace i (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 → L≤2*q := by
  classical
  intro f hBrace
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  obtain ⟨j,hj,⟨Z₀,_⟩,⟨Z₁,_⟩⟩ :=
    actual_three_root_brace_has_two_scoped_active_routes ban x num i q r t hBrace
  have hJ : j=1 := by
    fin_cases j
    · exact (hj rfl).elim
    · rfl
    · exfalso
      let P := actualPresentation Root g os B hinit
      have hGeom : RoutedConePort P true v xs (fun k=>(τ k).val) (r 0) 0 := .endpoint _ hF₀
      have hR₁ := Z₁.route
      change PairedPivotPath (cat∘next) key (num.symm i) q
        (masterScoreSelector x Z₁.sx∘key) (masterScoreSelector x Z₁.sy∘key) (t 2) (cat (.inl (r 2))) Z₁.path at hR₁
      rw [hR₂] at hR₁
      exact actual_endpoint_and_closure_cannot_share_effective_pivot hinit ban v xs hv (by omega)
        τ hτ hNamed e he tag q q (t 2) (t 0) _ _ _ _ (num.symm i) Z₁.path Z₀.path
        true (r 0) 0 hGeom hSup₀ hR₁ Z₀.route
  subst j
  have hCover := opposite_actual_routed_pivotal_paths_cover_all_named_gates hinit ban v xs hv
    τ hτ hNamed (r 0) (r 1) hSup₀ hSup₁ hF₀ hF₁ q q (t 0) (t 1) _ _ _ _
    (num.symm i) Z₀.path Z₁.path Z₀.route Z₁.route
  let ks := ((Z₀.path++Z₁.path).map key).toFinset
  let named (k : Fin L) : EffectiveScopedBase g os B ban := .inl (τ k)
  have hIncl : Finset.univ.image named⊆ks := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,he⟩ := hCover j
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨.inl a,ha,congrArg Sum.inl he⟩)
  have hSize : (Finset.univ.image named).card=L := by
    rw [Finset.card_image_of_injective _ (fun i j h=>
      named_cone_offers_distinct v xs hv τ hτ (Sum.inl.inj h))]
    simp
  have hA := paired_pivot_path_length_le_depth _ _ _ q _ _ _ _ _ Z₀.route
  have hB := paired_pivot_path_length_le_depth _ _ _ q _ _ _ _ _ Z₁.route
  calc
    L≤ks.card := hSize.symm.trans_le (Finset.card_le_card hIncl)
    _≤((Z₀.path++Z₁.path).map key).length := List.toFinset_card_le _
    _=Z₀.path.length+Z₁.path.length := by simp
    _≤2*q := by omega

end
end JSP960.TrueFourCycle
