module

public import TrueFourCycleEffectiveSignedResourceProxyTetraActualCell
public import TrueFourCycleEffectiveSignedResourceProxyTetraTailNoAtom
public import TrueFourCycleEffectiveSignedResourceProxyTetraCoarsePortBand
public import TrueFourCycleNativePortLifeNoAtom
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter Finset
open scoped BigOperators ENNReal Topology Classical
noncomputable section

set_option maxHeartbeats 6500000 in
/-- The tetra needs only a strictly positive survival tail and the
uniform upper 2Q. This is a separate production route: the old
physical private singleton calibration applies to the precise
ordered seed-disabled list, with three additionally banned faces. -/
theorem effective_proxy_tetra_actual_cell_coarse_production :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (z : ℕ) (h : PrefixTrace (lowerCommonSteps n)),
      let G := host (physicalCompleteGraph n) h
      let all := physicalCompleteOffers n
      (hY : NativeTerminalEndpoint n nativeC4CutA all G ∧
        (OwnedMarkedCore.tetra z).valid T G (T.a,T.b)) →
        EffectiveProxyTetraCellBand n T z h (lowerCommonD n) := by
  have hThin : nativeC4CutA≤2*(1/10000000000:ℝ) := native_c4_cut_a_thin
  filter_upwards [eventually_native_tetra_port_coarse_band native_c4_cut_a_pos hThin 3]
    with n hCoarse
  intro T z h G all hY
  let os := seedDisabledCatalog all G T
  let q := nativeTerminalDepth n
  let d := q/2-1
  let S := insert z (faceVerts T)
  let seed := tetraNamedSeed S
  let ban := tetraNamedBan seed os
  have hLive : seed⊆G.toFinset := fun e he=> (Finset.mem_filter.mp
    (show e∈within S G.toFinset by rw [hY.2.2]; exact he)).1
  let R := make_native_disabled_tetra_roles hY.1 T z hY.2.1 hLive
  have hBanSub : ban⊆os.toFinset := fun e he=>(Finset.mem_filter.mp he).1
  let F := (univ : Finset (Fin 3)).image (fun i=>(R.faces i).val)
  have hBan : ban⊆F := by
    intro U hU
    obtain ⟨i,hi⟩ := (R.exhaust U (List.mem_toFinset.mp (hBanSub hU))).mp hU
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have hCard : ban.card≤3 :=
    (Finset.card_le_card hBan).trans (by simpa [F] using
      (Finset.card_image_le (s:=(univ:Finset (Fin 3))) (f:=fun i=>(R.faces i).val)))
  have hInc (e : CutEdge G) : (incidence (os.toFinset \ (trimOffers os ban).toFinset) e.val).card≤3 := by
    refine (Finset.card_le_card ?_).trans hCard
    intro U hU
    have hM := Finset.mem_sdiff.mp (Finset.mem_filter.mp hU).1
    by_contra hh
    apply hM.2
    exact List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr ⟨List.mem_toFinset.mp hM.1,hh⟩)
  have hDepth : q/2≤d+1 := by unfold d; omega
  have hBudget : d≤2*q := by unfold d; omega
  constructor
  let P (e : HostEdge G) := nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban d e
  change ∀ e : HostEdge G,ContinuousOn (offLifetimeTail (P e)) (Set.Icc 0 1) ∧ _
  intro e
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  haveI : IsProbabilityMeasure (P e) := by
    unfold P nativeEffectivePortLifeLaw PriorityClockLaw.clockMeasure
    exact isProbabilityMeasure_map (measurable_effective_port_life_on_block ban e d).aemeasurable
  refine ⟨fun t ht=>(effective_life_tail_continuous_at_no_atom (P e)
    (native_effective_port_life_no_atom_below_two ban d e (ht.2.trans_lt (by norm_num)))).continuousWithinAt,?_⟩
  intro t ht
  have h := hCoarse all G hY.1 T ban hInc (2*q) d hDepth hBudget e t ht
  simpa only [P,effectiveProxySafeProfile,max_eq_right ht.1,effectiveLinkPhysicalProfile,
    benchmark,one_div] using h

#print axioms effective_proxy_tetra_actual_cell_coarse_production
end
end JSP960.TrueFourCycle
