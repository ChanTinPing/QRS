module

public import CriticalQueryTrueResidualForestActualCyclicFibreMean
public import CriticalQueryActualLateNativeCyclicForestReferenceBridge
public import CriticalQueryTrueResidualForestActualAverageSqrt
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1700000 in
theorem native_cyclic_forest_average_physical_score
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (r : ℕ) (hr : r≤U.card) (d : V)
    (K : Finset ℕ) [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    (ref : (C : NativeLabelledCycleBlock r)→FiniteLaw
      (Finset (nativeForestPositions r C×nativeForestPositions r C)))
    (score : Finset V→ℝ) (hScore : ∀ S,0≤score S)
    (hF : ∀ (e₀ : Fin r↪↥U), (nativeCyclicFineInjectionKey G U r K e₀).2.2=true →
      let C := nativeLabelledCycleKey r K (nativeInjectionPairs G U r e₀)
      let Y := ForestPhysicalRetained (V:=nativeForestPositions r C)
        (nativeCyclicFrozenResidue G U r K e₀) G (fun A=>A.IsAcyclic)
      ∀ [Fintype Y] [Nonempty Y],
      halfMassL1 (mapLaw (uniformFinite Y) (fun v=>forestCanonicalDirected
        (forestCanonicalRetainedDecode (nativeCyclicFrozenResidue G U r K e₀) G v))) (ref C) ≤
      Real.sqrt (pathMean (uniformFinite Y) (fun v=>score (nativeCyclicFrozenPins U r C e₀∪
        (univ : Finset (nativeForestPositions r C)).image v.val)))) :
    let P := nativeHostHoleLabelledLaw G U r hr d
    let key := nativeLabelledCycleKey r K
    let fine := nativeCyclicFineInjectionKey G U r K
    let I := uniformFinite (Fin r↪↥U)
    nativeCycleConditionalTV r P key ref≤
      Real.sqrt (pathMean I (fun e=>score (nativeCyclicInjectionRange U r e)))+
      eventProb I (fun e=>(fine e).2.2≠true) := by
  classical
  intro P key fine I
  let D := fun e=>score (nativeCyclicInjectionRange U r e)
  let B := fun z=>pathMean (nativeFiniteKeyFibre I fine z) D
  let E := fun z=>Real.sqrt (B z)
  have hE := native_cyclic_forest_tv_average_from_fine G U r hr d K ref E (by
    intro e₀ hGood C Y _ _
    have h := @hF e₀ hGood _ _
    dsimp only at h
    apply h.trans_eq
    apply congrArg Real.sqrt
    exact (@native_cyclic_fine_fibre_range_mean V _ _ G _ U r K _ _ e₀ hGood score _ _).symm)
  change nativeCycleConditionalTV r P key ref≤_ at hE
  apply hE.trans
  have hsum : pathMean I (fun e=>if (fine e).2.2=true then E (fine e) else 1)≤
      pathMean I (E ∘ fine)+eventProb I (fun e=>(fine e).2.2≠true) := by
    unfold pathMean eventProb
    rw [←Finset.sum_add_distrib]
    apply sum_le_sum
    intro e _
    by_cases h : (fine e).2.2=true
    · simp [h,Function.comp_apply]
    · simp only [ite_eq_right h,ite_eq_left h,Function.comp_apply,mul_one]
      have hh : 0≤I.mass e*E (fine e) :=
        mul_nonneg (I.nonneg e) (Real.sqrt_nonneg _)
      linarith
  refine hsum.trans (add_le_add_left ?_ _)
  rw [←pathMean_mapLaw]
  have hN (z) : 0≤B z := sum_nonneg (fun e _=>mul_nonneg ((nativeFiniteKeyFibre I fine z).nonneg e) (hScore _))
  have hj := forest_average_sqrt_subprobability (mapLaw I fine).mass B
    (mapLaw I fine).nonneg hN (by exact (mapLaw I fine).total.le)
  change pathMean (mapLaw I fine) E≤Real.sqrt (pathMean (mapLaw I fine) B) at hj
  refine hj.trans_eq ?_
  apply congrArg Real.sqrt
  exact native_key_fibre_mean I fine (fun _=>D)

#print axioms native_cyclic_forest_average_physical_score
end
end JSP960.CriticalQuery.FixedSample
