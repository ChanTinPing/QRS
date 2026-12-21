module

public import TrueFourCycleNativeLateTetraExteriorAnnealedSheet
public import TrueFourCycleNativeLateLongDisabledRows
public import TrueFourCycleNativeLateNamedPivotEffectiveActual
@[expose] public section

/-! Tetra exterior on the genuine shared prefix with an additional fixed
seed face disabled throughout the six physical sweeps. The prefix law
continues to use the complete original pool. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 9000000 in
theorem eventually_real_integer_tetra_disabled_ordinary_host :
    ∀ᶠ n : ℕ in atTop,∀ (g : Graph) (T₀ : Offer) (V : TetraNativeV n),
      let all := physicalCompleteOffers n
      let os := seedDisabledCatalog all g T₀
      let q := nativeTerminalDepth n
      let B := 2*q
      let seed := tetraNamedSeed V.val
      let ban := tetraNamedBan seed os
      NativeTerminalEndpoint n nativeC4CutA all g →
      ∀ hSeed : seed⊆g.toFinset,
      ∀ (roots : Fin 3→↑seed) (t : Fin 3→ℝ),
      ∃ cfg : TetraOrdinaryPrefixHost Unit g os B q n (sharedUpperRows n) seed V.val ban (lowerCommonD n),
        (∀ i,cfg.r i=nativeTerminalRoot B ⟨(roots i).val,hSeed (roots i).property⟩) ∧ cfg.t=t := by
  have ha : 0<nativeC4CutA := native_c4_cut_a_pos
  have hThin : nativeC4CutA≤2*(1/10000000000:ℝ) := by
    simpa only [sharedCutEta] using native_c4_cut_a_thin
  filter_upwards [eventually_native_late_seed_disabled_paid_rows ha hThin 78] with n hCal
  intro g T₀ V all os q B seed ban hG hSeed roots t
  let init := seed_disabled_catalog_eligible all g T₀
  have hSeedCard : seed.card=6 := tetraNamedSeed_card V.val V.property.1
  have hBan (T : Offer) (hT : T∈os) : T∈ban↔faceEdges T⊆seed := mem_tetraNamedBan hT
  have hTrim (e : HostEdge g) : (incidence (os.toFinset\(trimOffers os ban).toFinset) e.val).card≤78 :=
    (declared_tetra_initial_trim_removes_at_most_36_per_row seed hSeedCard os ban
      (fun T hT=>(hBan T hT).mp) e.val).trans (by decide)
  have hCal' := hCal all g hG T₀ ban hTrim
  have hQ : q≤B := by dsimp only [B]; omega
  let r (i : Fin 3) := nativeTerminalRoot (g:=g) (os:=os) B ⟨(roots i).val,hSeed (roots i).property⟩
  have hRoot (i : Fin 3) : (physicalCall (r i)).focus⊆seed ∧ (r i).history.back=[] ∧ (r i).parent=none := by
    refine ⟨?_,rfl,rfl⟩
    exact (nativeTerminalRoot_focus B _).symm ▸ Finset.singleton_subset_iff.mpr (roots i).property
  have hSup (i : Fin 3) : supportedFocus (r i) := by
    change (r i).focus.card≤1
    simp [r,nativeTerminalRoot,rootCall]
  let cfg : TetraOrdinaryPrefixHost Unit g os B q n (sharedUpperRows n) seed V.val ban (lowerCommonD n) :=
    { init := init
      r := r
      t := t
      roots := hRoot
      singleFocus := hSup
      canonical := fun e he=>hG.canonical e (List.mem_toFinset.mp he)
      bound := hG.bounded
      induced := tetraNamedSeed_induced (fun e he=>hG.canonical e (List.mem_toFinset.mp he)) hSeed
      hBan := hBan
      width := hCal'.1
      oldPrice := fun assayBan hLoss=>(hCal all g hG T₀ assayBan hLoss).2.2.2 B hQ
      omittedRate := hCal'.2.1
      singleRate := hCal'.2.2.1 B hQ }
  exact ⟨cfg,fun _=>rfl,rfl⟩

end
end JSP960.TrueFourCycle
