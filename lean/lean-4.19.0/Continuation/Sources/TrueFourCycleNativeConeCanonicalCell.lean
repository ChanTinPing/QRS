module

public import TrueFourCycleNativeConeExteriorCanonicalAlias
public import TrueFourCycleNativeSeedSixHost
@[expose] public section

/-! A fixed oriented open cone at the literal accepted cut. Its first
root is the original active root, and its two other root labels are
permuted only to match the canonical exterior proof. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeConeCanonicalHorizons {T : Offer} {L : ℕ}
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) : Fin 3→ℝ :=
  t∘nativeConeComparisonOrder (fun i=>(roots i).val) v xs

def nativeConeCanonicalOwnCell (n : ℕ) (T : Offer) {L : ℕ}
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (roots : Fin 3→{e // e∈faceEdges T})
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ := by
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog (physicalCompleteOffers n) G T
  let B := 2*nativeTerminalDepth n
  let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
  exact if traceGood (nativeC4Strong n) 0 g h then
    if hT : Eligible G T then
      (1/2:ℝ)*∑ p : OfferType os,∫ x,
        nativeOwnedCellRawScore (seed_disabled_catalog_eligible (physicalCompleteOffers n) G T)
          T (roots 0).val (.cone v L xs) phys p (nativeTerminalDepth n)
          (fun i=>nativeSeedScanRoot (physicalCompleteOffers n) B hT (roots i)) t x
        ∂(PriorityClockLaw.clockMeasure clockMeasure)
    else 0
  else 0

def nativeConeCanonicalEffectiveCell (n : ℕ) (T : Offer) {L : ℕ}
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (roots : Fin 3→{e // e∈faceEdges T})
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ := by
  let g := physicalCompleteGraph n
  let G := host g h
  exact if traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T ∧
    (OwnedMarkedCore.cone v L xs).valid T G (roots 0).val then
    match canonicalNativeLongOrdinaryCfg n T L v xs (nativeConeCanonicalHorizons roots t v xs) h with
    | none=>0
    | some y=>NativeConeCfg.effectiveScore y
  else 0

def nativeConeCanonicalTail (n : ℕ) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := physicalCompleteGraph n
  if bareSeed (host g) (fun z=>decide (traceGood (nativeC4Strong n) 0 g z))
    (conePathCore v xs) h then nativeConeCellCost (nativeTerminalDepth n) (sharedUpperRows n) L else 0

def nativeConeCanonicalExterior (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (roots : Fin 3→{e // e∈faceEdges T})
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let τ := nativeConeCanonicalHorizons roots t v xs
  actualNativeLongEffectiveLossAtPrefix n T L v xs
    (canonicalNativeLongOrdinaryCfg n T L v xs τ) h+
  actualNativeLongNamedEffectiveLossAtPrefix n T L v xs
    (canonicalNativeLongNamedCfg n T L v xs τ) h

theorem native_cone_canonical_exterior_nonneg (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (roots : Fin 3→{e // e∈faceEdges T})
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) :
    0≤nativeConeCanonicalExterior n T v xs roots t h := by
  unfold nativeConeCanonicalExterior actualNativeLongEffectiveLossAtPrefix
    actualNativeLongNamedEffectiveLossAtPrefix
  dsimp only
  apply add_nonneg
  · split
    · split <;> positivity
    · exact le_rfl
  · split
    · split <;> positivity
    · exact le_rfl

theorem native_cone_canonical_tail_nonneg (n : ℕ) {L : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (h : PrefixTrace (lowerCommonSteps n)) :
    0≤nativeConeCanonicalTail n v xs h := by
  unfold nativeConeCanonicalTail
  dsimp only
  split
  · exact native_cone_cell_cost_nonneg _ _ _
  · exact le_rfl

set_option maxHeartbeats 18000000 in
theorem actual_native_cone_own_cell_is_closed_of_invalid
    (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n))
    (hbad : ¬ (OwnedMarkedCore.cone v L xs).valid T
      (host (physicalCompleteGraph n) h) (roots 0).val) :
    nativeConeCanonicalOwnCell n T v xs roots t h=0 := by
  unfold nativeConeCanonicalOwnCell
  dsimp only
  split
  · split
    · simp [nativeOwnedCellRawScore,hbad]
    · rfl
  · rfl

set_option maxHeartbeats 38000000 in
theorem eventually_actual_native_canonical_cone_cell :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (xs : Fin (L+1)↪ℕ)
      (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      Function.Injective roots → (∀ j,t j≤1) → L≤2*nativeTerminalDepth n →
      |nativeConeCanonicalOwnCell n T v xs roots t h-
        nativeConeCanonicalEffectiveCell n T v xs roots t h|≤
        (1/2:ℝ)*nativeConeCanonicalExterior n T v xs roots t h+
          nativeConeCanonicalTail n v xs h := by
  classical
  filter_upwards [eventually_canonical_native_long_ordinary_cfg_is_actual,
    eventually_canonical_native_long_named_cfg_is_actual,eventually_canonical_native_C4_handoff,
    native_terminal_integer_bounds] with n hOrd hNamed hH hI
  intro T L v xs roots t h hInj ht hMax
  let g := physicalCompleteGraph n
  let G := host g h
  let all := physicalCompleteOffers n
  let q := nativeTerminalDepth n
  let ρ := nativeConeComparisonOrder (fun j=>(roots j).val) v xs
  let τ := nativeConeCanonicalHorizons roots t v xs
  let good := traceGood (nativeC4Strong n) 0 g h
  have hN := native_cone_canonical_exterior_nonneg n T v xs roots t h
  have hC := native_cone_canonical_tail_nonneg n v xs h
  have hRHS : 0≤(1/2:ℝ)*nativeConeCanonicalExterior n T v xs roots t h+
    nativeConeCanonicalTail n v xs h := by positivity
  by_cases hGood : good
  · by_cases hElig : Eligible G T
    · by_cases hV : (OwnedMarkedCore.cone v L xs).valid T G (roots 0).val
      · have hEnd : nativeC4Strong n (lowerCommonSteps n) G := by
          simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
        have hG : NativeTerminalEndpoint n nativeC4CutA all G :=
          (hH _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
        have hG' : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h := hGood
        obtain ⟨y,hy,hyT⟩ := hOrd T L v xs τ h hV.1 hV.2.1 hG hV.2.2.2.1 hV.2.2.2.2.1
        obtain ⟨X,hX,_⟩ := hNamed T L v xs τ h hV.1 hV.2.1 hG hV.2.2.2.1 hV.2.2.2.2.1
        let os := seedDisabledCatalog all G T
        let ban := nativeLongConeBan os (conePathCore v xs)
        let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
        let ord : EffectiveScopedBase G os (2*q) ban≃Fin
          (Fintype.card (EffectiveScopedBase G os (2*q) ban)) := Fintype.equivFin _
        obtain ⟨w,hw⟩ := canonical_native_long_named_cfg_reuses_ordinary n T L v xs τ h y hy ⟨X.2⟩
        let r (j : Fin 3) := nativeSeedScanRoot all (2*q) hElig (roots j)
        have hRoot : Function.Injective (fun i=>(roots i).val) :=
          fun _ _ a=>hInj (Subtype.ext a)
        have hRootsSeed (i : Fin 3) : (roots i).val∈conePathSeed v xs := by
          rw [←hV.2.2.2.1]
          exact (roots i).property
        have hOrder := native_cone_comparison_order_exact (fun i=>(roots i).val) v xs hRoot
          hRootsSeed hV.2.2.2.2.2.1
        have hRT : y.r=r∘ρ := by
          rw [y.literalRoots]
          funext i
          dsimp only [Function.comp_apply,r,nativeSeedScanRoot,nativeTerminalRoot]
          have hArg (S R : Finset (HostEdge G)) (hEq : S=R) :
              rootCall (os:=os) (L:=2*q) (y.labels i) S=rootCall () R := by
            rw [hEq,show y.labels i=() from Subsingleton.elim _ _]
          apply hArg
          by_cases h0 : i=0
          · subst i
            rw [ite_eq_left rfl]
            have hEdge : y.e₀.val = (roots (ρ 0)).val := y.h0.trans hOrder.1.symm
            exact congrArg (fun a : HostEdge G => ({a} : Finset (HostEdge G))) (Subtype.ext hEdge)
          · rw [ite_eq_right h0]
            by_cases h1 : i=1
            · subst i
              rw [ite_eq_left rfl]
              have hEdge : y.e₁.val = (roots (ρ 1)).val := y.h1.trans hOrder.2.1.symm
              exact congrArg (fun a : HostEdge G => ({a} : Finset (HostEdge G))) (Subtype.ext hEdge)
            · rw [ite_eq_right h1]
              have h2 : i=2 := by omega
              subst i
              have hEdge : y.e₂.val = (roots (ρ 2)).val := y.h2.trans hOrder.2.2.symm
              exact congrArg (fun a : HostEdge G => ({a} : Finset (HostEdge G))) (Subtype.ext hEdge)
        have hHost : ∀ U∈os,faceEdges U⊆G.toFinset :=
          fun U hU e he=>List.mem_toFinset.mpr
            (eligible_iff_edges.mp (y.init U hU) e (mem_faceEdges.mp he))
        have hFoc (i : Fin 3) : coversFocus (faceVerts T) (physicalCall (r i)).focus := by
          dsimp only [r]
          rw [native_seed_scan_root_focus]
          intro e he
          rw [Finset.mem_singleton.mp he]
          exact face_edge_endpoints (roots i).property
        have hq : 0<q := hI.2.2.1
        have hMain := actual_original_cone_cell_to_config_effective T (fun i=>(roots i).val)
          y hV hMax (by omega) (by omega) r t hRT hyT ht hHost hFoc phys ord
        have hSplit := actual_cone_exterior_split_with_named_word y hV.2.1 phys ord
        have hSeed : bareSeed (host g) (fun z=>decide (traceGood (nativeC4Strong n) 0 g z))
            (conePathCore v xs) h=true := by
          simp [bareSeed,hG',g,NativeConeCfg.core_live y]
        unfold nativeConeCanonicalOwnCell nativeConeCanonicalEffectiveCell nativeConeCanonicalExterior
          nativeConeCanonicalTail actualNativeLongEffectiveLossAtPrefix actualNativeLongNamedEffectiveLossAtPrefix
        dsimp only
        have hElig' : Eligible (host (physicalCompleteGraph n) h) T := hElig
        have hCombo : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
            Eligible (host (physicalCompleteGraph n) h) T ∧
            (OwnedMarkedCore.cone v L xs).valid T (host (physicalCompleteGraph n) h) (roots 0).val :=
          ⟨hG',hElig',hV⟩
        have hSeed' : bareSeed (host (physicalCompleteGraph n))
            (fun z => decide (traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) z))
            (conePathCore v xs) h = true := hSeed
        dsimp only [τ] at hy hw
        simp only [ite_eq_left hG',dite_eq_left hElig',ite_eq_left hCombo,hy,hw,ite_eq_left hSeed']
        exact hMain.trans (add_le_add_left
          (mul_le_mul_of_nonneg_left hSplit (by norm_num)) _)
      · rw [actual_native_cone_own_cell_is_closed_of_invalid _ _ _ _ _ _ _ hV]
        have hE : nativeConeCanonicalEffectiveCell n T v xs roots t h=0 := by
          simp [nativeConeCanonicalEffectiveCell,G,g,hV]
        rw [hE,sub_zero,abs_zero]
        exact hRHS
    · simpa [nativeConeCanonicalOwnCell,nativeConeCanonicalEffectiveCell,g,G,hElig] using hRHS
  · have hBad : ¬ traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h := hGood
    have hCombo : ¬ (traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
        Eligible (host (physicalCompleteGraph n) h) T ∧
        (OwnedMarkedCore.cone v L xs).valid T (host (physicalCompleteGraph n) h) (roots 0).val) :=
      fun hOk => hBad hOk.1
    simpa only [nativeConeCanonicalOwnCell,nativeConeCanonicalEffectiveCell,
      ite_eq_right hBad,ite_eq_right hCombo,sub_zero,abs_zero] using hRHS

end
end JSP960.TrueFourCycle
