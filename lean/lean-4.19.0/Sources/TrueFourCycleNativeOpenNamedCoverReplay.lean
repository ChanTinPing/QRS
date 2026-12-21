module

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

theorem mem_projectedInvokes_iff
    {O C K : Type*} (kind : O→Option K) (trace : List (Action C O)) (k : K) :
    k∈projectedInvokes kind trace ↔ ∃ c o,Action.invoke c o∈trace ∧ kind o=some k := by
  unfold projectedInvokes
  constructor
  · intro h
    obtain ⟨a,ha,hk⟩ := List.mem_filterMap.mp h
    cases a with
    | read c o => cases hk
    | invoke c o => exact ⟨c,o,ha,hk⟩
  · rintro ⟨c,o,ho,hk⟩
    exact List.mem_filterMap.mpr ⟨.invoke c o,ho,hk⟩

theorem routed_marked_path_named_gate_reaches_one_scan
    (ban : Finset Offer) (x : ScopeKeys g os B ban Bool→ℝ)
    (pivot : EffectiveScopedBase g os B ban) (q : ℕ)
    (c : Call Root g os B) (t : ℝ)
    (Z : ScopedActiveRoute ban x pivot q c t)
    (a : Address Root g os B) (ha : Sum.inl a∈Z.path) :
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let nxt := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    (∃ s : EffectiveScopedBase g os B ban→Bool, (s=Z.sx∨s=Z.sy) ∧
      a.2∈projectedInvokes (routedNamedInvokeKey ban)
        (timed (masterScoreSelector x s∘key) cat nxt q (.inl c) t).1) := by
  intro key cat nxt
  have go (s : EffectiveScopedBase g os B ban→Bool)
      (hs : Event.enter (.inl a)∈(scannerVisits (cat∘nxt) (masterScoreSelector x s∘key)
        q t (cat (.inl c))).1) :
      a.2∈projectedInvokes (routedNamedInvokeKey ban)
        (timed (masterScoreSelector x s∘key) cat nxt q (.inl c) t).1 := by
    rw [←congrArg Prod.fst (timed_forget (masterScoreSelector x s∘key) cat nxt q (.inl c) t)] at hs
    obtain ⟨y,hy,hY⟩ := List.mem_map.mp hs
    cases y with
    | read c o => cases hY
    | invoke c o =>
      change Event.enter o=Event.enter (.inl a) at hY
      cases hY
      exact (mem_projectedInvokes_iff _ _ _).mpr ⟨c,_,hy,rfl⟩
  rcases pairedPivotPath_entered_either (cat∘nxt) key pivot q Z.route (.inl a) ha with h|h
  · exact ⟨Z.sx,Or.inl rfl,go _ h⟩
  · exact ⟨Z.sy,Or.inr rfl,go _ h⟩

set_option maxHeartbeats 18500000 in
theorem nonzero_open_brace_named_coverage_in_original
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i) (hL : 3≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hNamed : ∀ T∈os,T∈ban↔∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hF₀ : (physicalCall (r 0)).focus={coneSpoke v xs 0})
    (hF₁ : (physicalCall (r 1)).focus={coneSpoke v xs (Fin.last L)})
    (hSup₀ : supportedFocus (r 0)) (hSup₁ : supportedFocus (r 1))
    (e : HostEdge g) (he : e.val=conePathClosure xs) (tag : Root)
    (hR₂ : r 2=rootCall tag {e})
    (whole : CatalogTape Root g os B) :
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    (∀ (j : Fin 6) (U : OfferType os),
       let s := (sixSelectorMode j).pick num (num.symm i)
       U∈projectedInvokes (routedNamedInvokeKey ban)
         (timed (masterScoreSelector x s∘key) cat next q (.inl (r (sixSelectorRoot j))) (t (sixSelectorRoot j))).1 →
       ∃ c a,Action.invoke c a∈whole ∧ a.2=U) →
    activePassiveBrace i (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ∀ j : Fin L,∃ c a,Action.invoke c a∈whole ∧ a.2=τ j := by
  classical
  intro key cat next f hReplay hBrace
  obtain ⟨j,hj,⟨Z₀,hZ₀⟩,⟨Z₁,hZ₁⟩⟩ :=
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
  intro j
  obtain ⟨a,ha,hU⟩ := hCover j
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨s,hs,hV⟩ := routed_marked_path_named_gate_reaches_one_scan ban x (num.symm i) q (r 0) (t 0) Z₀ a h
    have hS : s=scopedFullSelector num i false∨s=scopedFullSelector num i true := by
      rcases hs with eq|eq <;> rcases hZ₀ with h|h
      · exact Or.inl (eq.trans h.1)
      · exact Or.inr (eq.trans h.1)
      · exact Or.inr (eq.trans h.2)
      · exact Or.inl (eq.trans h.2)
    rcases hS with rfl|rfl
    · apply hReplay 0 (τ j)
      rw [←hU]
      simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hV
    · apply hReplay 1 (τ j)
      rw [←hU]
      simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hV
  · obtain ⟨s,hs,hV⟩ := routed_marked_path_named_gate_reaches_one_scan ban x (num.symm i) q (r 1) (t 1) Z₁ a h
    have hS : s=scopedPrefixSelector num (i.val+1)∨s=scopedPrefixSelector num i.val := by
      rcases hs with eq|eq <;> rcases hZ₁ with h|h
      · exact Or.inl (eq.trans h.1)
      · exact Or.inr (eq.trans h.1)
      · exact Or.inr (eq.trans h.2)
      · exact Or.inl (eq.trans h.2)
    rcases hS with rfl|rfl
    · apply hReplay 2 (τ j)
      rw [←hU]
      simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hV
    · apply hReplay 3 (τ j)
      rw [←hU]
      simpa [sixSelectorMode,OrdinalPivotSelector.pick,sixSelectorRoot,key,cat,next] using hV

end
end JSP960.TrueFourCycle

