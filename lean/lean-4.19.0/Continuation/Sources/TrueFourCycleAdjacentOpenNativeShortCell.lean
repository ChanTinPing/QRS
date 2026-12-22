module

-- Source only. Named actual angular endpoint, retaining the absent third port separately.
public import TrueFourCycleAdjacentOpenNativeShortReindex
public import TrueFourCycleAdjacentOpenCanonicalRealShortBills
public import TrueFourCycleAdjacentOpenRetainedKernelRow
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory Set Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open scoped Classical BigOperators Topology
noncomputable section
local instance (g : Graph) (v : GraphVertex g) (D : ℝ) (L a b : ℕ) :
    Fintype (AdjacentAnchoredPhysicalWord g v D L a b) := by
  unfold AdjacentAnchoredPhysicalWord AdjacentOpenRealWord
  exact Fintype.ofFinite _

def adjacentOpenSpokeWedgeKey (n : ℕ) (g : Graph) (u : GraphVertex g)
    (hG : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (a b : effectivePhysicalSpoke g u) (hDiff : a≠b) : AdjacentWedgeKey n := by
  let v : Fin n := ⟨u.val,effective_physical_graph_vertex_bound n g u hG hN⟩
  let f := effectivePhysicalRimOf n g u hG hN
  have h₀ (x : effectivePhysicalSpoke g u) : v≠f x := by
    intro h
    exact (star_edge_offEndpoint u.val x.val.val (hG _ x.val.property) x.property).2
      (congrArg Fin.val h).symm
  have h₁ : f a≠f b := fun h=>hDiff
    (effective_physical_offendpoint_injective g u hG (congrArg Fin.val h))
  exact ⟨(v,f a,f b),h₀ a,h₀ b,h₁⟩

def adjacentOpenNativePhysicalShortCell {n : ℕ} {D : ℝ}
    (hist : PrefixTrace (lowerCommonSteps n))
    (hG : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.1<e.2)
    (hN : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.2<n)
    (u : GraphVertex (host (physicalCompleteGraph n) hist))
    (a b : effectivePhysicalSpoke (host (physicalCompleteGraph n) hist) u)
    (L : ℕ) (x : AdjacentAnchoredPhysicalWord (host (physicalCompleteGraph n) hist)
      u D L (offEndpoint u.val a.val.val) (offEndpoint u.val b.val.val)) : ℝ :=
  if hDiff : a≠b then
    if hL : 2≤L then
      let w := adjacentOpenSpokeWedgeKey n _ u hG hN a b hDiff
      let X := adjacentAnchoredPhysicalToGenuine L u (n:=n) hL hG hN x
      nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val X.val.val.val w.roots (fun _=>1) hist
    else 0
  else 0

theorem adjacent_open_actual_short_head_physical_sum {n : ℕ} {D : ℝ} (hD : D≠0)
    (hist : PrefixTrace (lowerCommonSteps n))
    (hG : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.1<e.2)
    (hN : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.2<n)
    (hLengths : (adjacentOpenNativeActiveLengths n).filter (fun L=>L<adjacentOpenNativeLongStart n)=
      adjacentOpenActualShortLengths n)
    (u : GraphVertex (host (physicalCompleteGraph n) hist))
    (a b : effectivePhysicalSpoke (host (physicalCompleteGraph n) hist) u) (hDiff : a≠b) :
    adjacentOpenNativeShortPhysical hist hG hN u a b=
      ∑ L∈adjacentOpenActualShortLengths n,
        ∑ x : AdjacentAnchoredPhysicalWord _ u D L (offEndpoint u.val a.val.val)
          (offEndpoint u.val b.val.val),
          adjacentOpenNativePhysicalShortCell hist hG hN u a b L x := by
  let G := host (physicalCompleteGraph n) hist
  let w := adjacentOpenSpokeWedgeKey n G u hG hN a b hDiff
  change adjacentOpenDenseWedge (fun q=>nativeAdjacentEffectiveBelowLogSquare q hist) w.v w.a w.c = _
  unfold adjacentOpenDenseWedge
  rw [dite_eq_left (show w.v≠w.a ∧ w.v≠w.c ∧ w.a≠w.c from w.property)]
  change nativeAdjacentEffectiveBelowLogSquare w hist=_
  have h := adjacent_open_native_short_physical_roster D hD hist w u.property hLengths hG hN
  dsimp only at h
  rw [h]
  apply sum_congr rfl
  intro L hL
  have hL₂ : 2≤L := (mem_filter.mp hL).2
  apply sum_congr rfl
  intro x _
  simp only [adjacentOpenNativePhysicalShortCell,dite_eq_left hDiff,dite_eq_left hL₂,w]
  rfl

set_option maxHeartbeats 5500000 in
/-- Rigidity of each actual short cell against the same common limiting
life field on its genuine word. The long-depth cutoff has already been paid. -/
theorem eventually_adjacent_open_native_physical_short_cell_bills {a v : ℝ}
    (ha : 0<a) (haη : a/4≤2*sharedCutEta) (hv : 0<v) (hvη : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ hist : PrefixTrace (lowerCommonSteps n),
      let G := host (physicalCompleteGraph n) hist
      degreeGateStrongPrefix n r a (lowerCommonSteps n) G →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G →
      let D := lowerCommonD n
      let os := suffixCatalog (physicalCompleteOffers n) G
      let Γ := physicalCatalog G os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let ε := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      ∃ (K : C(ClockWindow,(CutEdge G×CutFace os.toFinset)→ℝ)) (law : CutEdge G→Measure ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        (∀ e,IsProbabilityMeasure (law e)) ∧ (∀ e,Continuous (offLifetimeTail (law e))) ∧
        (∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) ∧
        ∀ (hG : ∀ e∈G.toFinset,e.1<e.2) (hN : ∀ e∈G.toFinset,e.2<n)
          (u : GraphVertex G) (i j : effectivePhysicalSpoke G u),
          i≠j → edge (offEndpoint u.val i.val.val) (offEndpoint u.val j.val.val)∉G.toFinset →
          ∀ L∈adjacentOpenActualShortLengths n,
            ∀ x : AdjacentAnchoredPhysicalWord G u D L (offEndpoint u.val i.val.val)
              (offEndpoint u.val j.val.val),
            let ν := effectiveLabelPathLifetimes x.val.val (fun e=>law e.val) (effectiveProxyFullRimLaw G u law)
            |adjacentOpenNativePhysicalShortCell hist hG hN u i j L x-adjacentOpenPathCovariance ν 1 1|≤
              (20*(2*(L:ℝ)+1)*ε)*adjacentOpenPositiveProbeMass ν 1 1 := by
  filter_upwards [eventually_adjacent_open_canonical_real_short_bills ha haη hv hvη
      (c:=1) zero_le_one,eventually_adjacent_open_exact_log_square_cut,
      eventually_adjacent_open_actual_cut_scale] with n hBills hCut hScale
  intro r hist G hStrong hGood hNative D os Γ ε
  obtain ⟨K,law,hK,hPriv,hP,hCont,hLaw,hNativeBills⟩ := hBills r hist hStrong hGood hNative
  refine ⟨K,law,hK,hPriv,hP,hCont,hLaw,?_⟩
  intro hG hN u i j hDiff hMiss L hL x ν
  have hD : 0<D := hScale.2.2.1
  have hL₂ : 2≤L := (mem_filter.mp hL).2
  have hM : L<adjacentOpenNativeLongStart n := mem_range.mp (mem_filter.mp hL).1
  obtain ⟨hM₂,hε,hε₁,hTime⟩ := hCut
  obtain ⟨_,hSize,hCap,hSmall⟩ := hTime L hM
  let w := adjacentOpenSpokeWedgeKey n G u hG hN i j hDiff
  let X := adjacentAnchoredPhysicalToGenuine L u (n:=n) hL₂ hG hN x
  have h₀ : w.v.val∈graphEndpoints G := u.property
  have hX : adjacentLiteralOpenCellLive G w.v.val X.val.val.val := X.property
  have hNative := (hNativeBills L w h₀ X.val hX hL₂ hCap hMiss
    (by simpa only [one_mul] using hSize)).1 hSmall
  have hWord := adjacent_open_native_word_law_rigid u hD.ne' hL₂ hG hN x
  dsimp only at hWord
  have hCompare : |adjacentOpenNativePhysicalShortCell hist hG hN u i j L x-
      adjacentOpenPathCovariance ν 1 1|≤adjacentOpenTrimBill ν 1 1 ε := by
    simp only [adjacentOpenNativePhysicalShortCell,dite_eq_left hDiff,dite_eq_left hL₂]
    unfold ν
    rw [←hWord]
    exact hNative
  have hCard : Fintype.card (EffectivePathLifeKey L)=2*L+1 := by
    simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
    omega
  refine hCompare.trans ?_
  simpa only [hCard,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    using adjacent_open_short_trim_bill_linear ν 1 1 hε hε₁ hSmall

#print axioms adjacent_open_actual_short_head_physical_sum
#print axioms eventually_adjacent_open_native_physical_short_cell_bills
end
end JSP960.TrueFourCycle
