module

public import TrueFourCycleNonincidentNativePrefix
public import TrueFourCycleDirectActualAnneal
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section

def nativeDirectNuisanceDiff (n : ℕ) (roots : Finset ℕ) (z : Offer)
    (e : Edge) (s : ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := host (physicalCompleteGraph n) h
  let os := nativeNonincidentMask (suffixCatalog (physicalCompleteOffers n) g) roots z
  let off := os.filter fun T=>decide (T≠z)
  ((PriorityClockLaw.clockMeasure clockMeasure)
    {x : OfferType os→ℝ | differsOn e (scan g (openedOrder off (forwardNamedPrio x) s)).1
      (scan g (openedOrder os (forwardNamedPrio x) s)).1}).toReal

set_option exponentiation.threshold 1520 in
set_option maxHeartbeats 800000 in
/-- Nuisance may be checked on a child chord, not just on an original rim.
The entire observed seed is carried (not just the live original rims),
so the subsequent chord budget is available uniformly in time. -/
theorem eventually_direct_nuisance_price :
    ∀ᶠ n : ℕ in atTop,∀ (z : Offer) (_hz : z∈physicalCompleteOffers n)
      (e f : Edge) (S : Finset Edge) (y : ℕ) (s : ℝ) (_hs : s≤1)
      (_hf : f∈faceEdges z) (_hy : y∉faceVerts z) (_heY : y=e.1 ∨ y=e.2)
      (_hFour : ({e.1,e.2,f.1,f.2}:Finset ℕ).card=4)
      (_hne : e≠f) (_hS : S.card≤7) (_he : e∈S),
      let roots := faceVerts z∪{y}
      let T := physicalCompleteOffers n
      let G := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let Q := prefixLaw T H G
      let k := nativeTerminalDepth n
      let D := lowerCommonD n
      let q := paddedPrefixDensity (nativeTerminalWidth n) H n (lowerCommonM₀ n)
        ((n:ℝ)^(-nativeC4CutA)) (lowerCommonEll n)
      let θ := (1+3*(n:ℝ)^(-nativeC4CutA/4))^2*timeBudget D
      (∑ h∈Q.outcomes,Q.weight h*
        (if traceGood (nativeC4Strong n) 0 G h ∧ within roots (host G h).toFinset=S then
          nativeDirectNuisanceDiff n roots z e s h else 0)) ≤
      4*(n:ℝ)^(-20:ℝ)+2*(n:ℝ)^(-16:ℝ)+
        81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*q^(S.card+1)*
          (1+2*D)^1520*Real.exp (3*((n:ℝ)*q^2)*θ) := by
  classical
  filter_upwards [eventually_nonincident_native_prefix_bound] with n hNative
  intro z hz e f S y s hs hf hy heY hFour hne hS he roots T G H Q k D q θ
  obtain ⟨hEnd,hMass⟩ := hNative z hz e f S y s (hs.trans (by norm_num)) hf hy heY hFour hne hS
  refine le_trans ?_ hMass
  unfold mixedClockMass
  apply Finset.sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  by_cases hp : traceGood (nativeC4Strong n) 0 G h ∧ within roots (host G h).toFinset=S
  · let g := host G h
    let os := nativeNonincidentMask (suffixCatalog T g) roots z
    rw [ite_eq_left hp]
    by_cases hLive : Eligible g z
    · have hE : e∈g.toFinset := by
        have hT := he
        rw [←hp.2] at hT
        exact (Finset.mem_filter.mp hT).1
      have hF : f∈g.toFinset := List.mem_toFinset.mpr
        ((eligible_iff_edges.mp hLive) f (mem_faceEdges.mp hf))
      have hSeed : S⊆within roots g.toFinset := by rw [hp.2]
      let K := real_nonincident_native_config hz (hEnd h hp.1) hLive
        (⟨e,hE⟩:HostEdge g) (⟨f,hF⟩:HostEdge g) hf hy heY hSeed hFour
      have hP : (PriorityClockLaw.clockMeasure clockMeasure) {x | K.physicalDiff s x} =
          (PriorityClockLaw.clockMeasure clockMeasure) {x | K.directPhysicalDiff s x} := by
        convert native_nonincident_actual_iid_projection K s using 1
        congr 2
        exact Subsingleton.elim _ _
      have hAE₀ := (native_nonincident_ambient_physical_scan_ae K s hs).mono (fun x hx =>
        (show nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e ↔
          K.physicalDiff s x from hx).symm)
      have hAE : {x | K.physicalDiff s x} =ᶠ[ae (PriorityClockLaw.clockMeasure clockMeasure)]
          {x | nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e} := by
        change ∀ᵐ x ∂(PriorityClockLaw.clockMeasure clockMeasure),
          K.physicalDiff s x ↔ nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e
        convert hAE₀ using 1
        congr 2
        exact Subsingleton.elim _ _
      have hA := measure_congr hAE
      have hC : nativeDirectNuisanceDiff n roots z e s h =
        ((PriorityClockLaw.clockMeasure clockMeasure)
          {x | nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e}).toReal := by
        change ((PriorityClockLaw.clockMeasure clockMeasure) {x | K.directPhysicalDiff s x}).toReal=_
        exact congrArg ENNReal.toReal (hP.symm.trans hA)
      rw [hC]
      refine ENNReal.toReal_mono ?_ (measure_mono ?_)
      · change (PriorityClockLaw.clockMeasure clockMeasure) _ ≠ ⊤
        unfold PriorityClockLaw.clockMeasure
        let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
        exact measure_ne_top _ _
      · exact fun x hx => ⟨hp.1, hLive, hE, hF, hSeed, hx⟩
    · have hAbsent : z∉os := by
        intro hz'
        have hMem := ((native_nonincident_mask_mem _ _ _ _).mp hz').1
        exact hLive (c4_suffix_catalog_eligible _ _ z hMem)
      have hEq : os.filter (fun T=>decide (T≠z))=os := by
        apply List.filter_eq_self.mpr
        intro U hU
        exact decide_eq_true (fun hUZ=>hAbsent (hUZ ▸ hU))
      unfold nativeDirectNuisanceDiff
      change ((PriorityClockLaw.clockMeasure clockMeasure)
        {x : OfferType os→ℝ | differsOn e
          (scan g (openedOrder (os.filter fun T=>decide (T≠z)) (forwardNamedPrio x) s)).1
          (scan g (openedOrder os (forwardNamedPrio x) s)).1}).toReal≤_
      rw [hEq]
      have hEmpty : {x : OfferType os → ℝ | differsOn e
          (scan g (openedOrder os (forwardNamedPrio x) s)).1
          (scan g (openedOrder os (forwardNamedPrio x) s)).1} = ∅ := by
        ext x
        simp [differsOn]
      rw [hEmpty, measure_empty, ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
  · rw [ite_eq_right hp]
    exact ENNReal.toReal_nonneg

end
end JSP960.TrueFourCycle
