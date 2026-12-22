module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeCfgSplit
public import TrueFourCycleOpenWedgeCanonicalOwnCell
public import TrueFourCycleOpenWedgeRosterTail
@[expose] public section

/-! One literal oriented owner, with the exact full ordinary/named
loss charged on the common prefix. Exteriors ignore the dummy row. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Filter
open scoped BigOperators Topology Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeOpenWedgeCanonicalEffectiveCell (n : ℕ) (T : Offer) {L : ℕ}
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ := by
  let g := physicalCompleteGraph n
  let G := host g h
  let f := conePathClosure xs
  let V := f::G
  exact if traceGood (nativeC4Strong n) 0 g h ∧ f∉G.toFinset ∧ Eligible V T ∧
      (OpenWedgeChartCore.mk L xs).valid T V v (roots 0).val f then
    match canonicalNativeOpenWedgeOrdinaryCfg n T L v xs t h with
    | none=>0
    | some y=>OpenWedgeNativeConeCfg.effectiveScore y
  else 0

def nativeOpenWedgeCanonicalTail (n : ℕ) {L : ℕ}
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := physicalCompleteGraph n
  if bareSeed (host g) (fun z=>decide (traceGood (nativeC4Strong n) 0 g z))
    ((conePathCore v xs).erase (conePathClosure xs)) h
  then nativeConeCellCost (nativeTerminalDepth n) (sharedUpperRows n) L else 0

def nativeOpenWedgeCanonicalExterior (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  nativeOpenWedgeFullOrdinaryLossAtPrefix n T L v xs (canonicalNativeOpenWedgeOrdinaryCfg n T L v xs t) h+
  nativeOpenWedgeFullNamedLossAtPrefix n T L v xs (canonicalNativeOpenWedgeNamedCfg n T L v xs t) h

theorem native_open_wedge_canonical_tail_nonneg (n : ℕ) {L : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (h : PrefixTrace (lowerCommonSteps n)) :
    0≤nativeOpenWedgeCanonicalTail n v xs h := by
  unfold nativeOpenWedgeCanonicalTail
  dsimp only
  split
  · exact native_cone_cell_cost_nonneg _ _ _
  · exact le_rfl

theorem native_open_wedge_canonical_exterior_nonneg (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ)
    (xs : Fin (L+1)↪ℕ) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) :
    0≤nativeOpenWedgeCanonicalExterior n T v xs t h := by
  unfold nativeOpenWedgeCanonicalExterior nativeOpenWedgeFullOrdinaryLossAtPrefix
    nativeOpenWedgeFullNamedLossAtPrefix
  dsimp only
  apply add_nonneg
  · split
    · split <;> positivity
    · exact le_rfl
  · split
    · split <;> positivity
    · exact le_rfl

set_option maxHeartbeats 30000000 in
theorem eventually_actual_native_open_wedge_canonical_cell :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (xs : Fin (L+1)↪ℕ)
      (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      (∀ j,xs j<n) → L≤2*nativeTerminalDepth n →
      (roots 0).val=coneSpoke v xs 0 →
      (roots 1).val=coneSpoke v xs (Fin.last L) →
      (roots 2).val=conePathClosure xs →
      (∀ j,t j≤1) →
      |nativeOpenWedgeCanonicalOwnCell n T v xs roots t h-
        nativeOpenWedgeCanonicalEffectiveCell n T v xs roots t h|≤
        (1/2:ℝ)*nativeOpenWedgeCanonicalExterior n T v xs t h+
          nativeOpenWedgeCanonicalTail n v xs h := by
  classical
  filter_upwards [eventually_canonical_native_open_wedge_ordinary_cfg_actual,
    eventually_canonical_native_open_wedge_named_cfg_actual,eventually_canonical_native_C4_handoff,
    native_terminal_integer_bounds] with n hOrd hNamed hH hI
  intro T L v xs roots t h hLab hMax h0 h1 h2 ht
  let g := physicalCompleteGraph n
  let G := host g h
  let fake := conePathClosure xs
  let V := fake::G
  let all := physicalCompleteOffers n
  let q := nativeTerminalDepth n
  let good := traceGood (nativeC4Strong n) 0 g h
  have hN := native_open_wedge_canonical_exterior_nonneg n T v xs t h
  have hC := native_open_wedge_canonical_tail_nonneg n v xs h
  have hRHS : 0≤(1/2:ℝ)*nativeOpenWedgeCanonicalExterior n T v xs t h+
    nativeOpenWedgeCanonicalTail n v xs h := by positivity
  by_cases hGood : good ∧ fake∉G.toFinset
  · by_cases hT : Eligible V T
    · by_cases hv : (OpenWedgeChartCore.mk L xs).valid T V v (roots 0).val fake
      · have hEnd : nativeC4Strong n (lowerCommonSteps n) G := by
          simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood.1
        have hG : NativeTerminalEndpoint n nativeC4CutA all G :=
          (hH _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
        obtain ⟨y,hy,hyT⟩ := hOrd T L v xs t h hv.1 hv.2.1 hLab hG hGood.2 hv.2.2.2.1 hv.2.2.2.2.1
        obtain ⟨Y,_,_⟩ := hNamed T L v xs t h hv.1 hv.2.1 hLab hG hGood.2 hv.2.2.2.1 hv.2.2.2.2.1
        obtain ⟨w,hw⟩ := canonical_native_open_wedge_named_cfg_reuses_ordinary n T L v xs t h y hy ⟨Y.2⟩
        let os := seedDisabledCatalog all G T
        let ban := nativeLongConeBan os (conePathCore v xs)
        let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
        let ord : EffectiveScopedBase V os (2*q) ban≃Fin
          (Fintype.card (EffectiveScopedBase V os (2*q) ban)) := Fintype.equivFin _
        let r (j : Fin 3) : Call Unit V os (2*q) := openWedgeSeedRoot (2*q) hT (roots j)
        have hRT : y.r=r := by
          rw [y.literalRoots]
          funext i
          dsimp only [r,openWedgeSeedRoot]
          have hArg (S R : Finset (HostEdge V)) (hEq : S=R) :
              rootCall (os:=os) (L:=2*q) (y.labels i) S=rootCall () R := by
            rw [hEq,show y.labels i=() from Subsingleton.elim _ _]
          apply hArg
          by_cases hi : i=0
          · subst i
            rw [ite_eq_left rfl]
            apply congrArg (fun e : HostEdge V => ({e} : Finset (HostEdge V)))
            exact Subtype.ext (y.h0.trans h0.symm)
          · rw [ite_eq_right hi]
            by_cases hj : i=1
            · subst i
              rw [ite_eq_left rfl]
              apply congrArg (fun e : HostEdge V => ({e} : Finset (HostEdge V)))
              exact Subtype.ext (y.h1.trans h1.symm)
            · rw [ite_eq_right hj]
              have hk : i=2 := by omega
              subst i
              apply congrArg (fun e : HostEdge V => ({e} : Finset (HostEdge V)))
              exact Subtype.ext (y.h2.trans h2.symm)
        have hq : 0<q := hI.2.2.1
        have hMain := actual_owned_cone_integral_error_two_costs_open_wedge y hv.2.1 hv.1 hMax
          (by omega : 0<2*q) (by omega : q≤2*q) (fun j=>hyT ▸ ht j) phys ord
        have hSplit := actual_open_wedge_exterior_split_with_named_word y hv.2.1 phys ord
        have hS : (conePathCore v xs).erase fake⊆G.toFinset := by
          intro e he
          obtain ⟨hne,hE⟩ := Finset.mem_erase.mp he
          have hL := OpenWedgeNativeConeCfg.core_live y hE
          change e∈V.toFinset at hL
          rw [show V=fake::G from rfl,List.toFinset_cons] at hL
          exact (Finset.mem_insert.mp hL).resolve_left hne
        have hOk : bareSeed (host g) (fun z=>decide (traceGood (nativeC4Strong n) 0 g z))
            ((conePathCore v xs).erase fake) h=true := by
          simp only [bareSeed,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨hGood.1,hS⟩
        have hInv (p : OfferType os) (x : RealKeys os Bool→ℝ) :
            nativeOpenWedgeCellRawScore y.init T v (roots 0).val fake ⟨L,xs⟩ phys p q r t x=
            nativePhysicalConeOwned_open_wedge y phys p x := by
          rw [←hRT,←hyT]
          exact native_open_wedge_owner_eq_cfg_score y T (roots 0).val fake hv phys p x
        have hGood' : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h := hGood.1
        unfold nativeOpenWedgeCanonicalOwnCell nativeOpenWedgeCanonicalEffectiveCell
          nativeOpenWedgeCanonicalExterior nativeOpenWedgeCanonicalTail
          nativeOpenWedgeFullOrdinaryLossAtPrefix nativeOpenWedgeFullNamedLossAtPrefix
        dsimp only
        rw [ite_eq_left hGood,dite_eq_left hT,ite_eq_left ⟨hGood.1,hGood.2,hT,hv⟩,hy,ite_eq_left hOk,
          ite_eq_left hGood',ite_eq_left hGood',hw]
        have hSum :
            (∑ p : OfferType os,∫ x,nativeOpenWedgeCellRawScore y.init T v (roots 0).val fake
              ⟨L,xs⟩ phys p q r t x ∂(PriorityClockLaw.clockMeasure clockMeasure))=
            (∑ p : OfferType os,∫ x,nativePhysicalConeOwned_open_wedge y phys p x
              ∂(PriorityClockLaw.clockMeasure clockMeasure)) := by
          simp_rw [hInv]
        dsimp only
        rw [hSum]
        exact hMain.trans (add_le_add_left (mul_le_mul_of_nonneg_left hSplit (by norm_num : (0:ℝ) ≤ 1/2)) _)
      · rw [native_open_wedge_cell_not_valid_zero n T v xs roots t h hv]
        have hE : nativeOpenWedgeCanonicalEffectiveCell n T v xs roots t h=0 := by
          unfold nativeOpenWedgeCanonicalEffectiveCell
          dsimp only
          exact ite_eq_right (fun he=>hv he.2.2.2)
        rw [hE,sub_zero,abs_zero]
        exact hRHS
    · unfold nativeOpenWedgeCanonicalOwnCell nativeOpenWedgeCanonicalEffectiveCell
      dsimp only
      rw [ite_eq_left hGood,dite_eq_right hT,ite_eq_right (fun he=>hT he.2.2.1),sub_zero,abs_zero]
      exact hRHS
  · unfold nativeOpenWedgeCanonicalOwnCell nativeOpenWedgeCanonicalEffectiveCell
    dsimp only
    rw [ite_eq_right hGood,ite_eq_right (fun he=>hGood ⟨he.1,he.2.1⟩),sub_zero,abs_zero]
    exact hRHS

end
end JSP960.TrueFourCycle
