module

public import TrueFourCycleNativeLateTetraExteriorCanonicalSumDisabled
@[expose] public section

/-! Tetra exterior on the genuine shared prefix with an additional fixed
seed face disabled throughout the six physical sweeps. The prefix law
continues to use the complete original pool. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def actualTetraDisabledOrdinaryLossAtPrefix (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (roots : Fin 3→↑(tetraNamedSeed V.val)) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog all G T₀
  let q := nativeTerminalDepth n
  let B := 2*q
  let seed := tetraNamedSeed V.val
  let ban := tetraNamedBan seed os
  if hh : traceGood (nativeC4Strong n) 0 g h ∧ seed⊆G.toFinset then
    let r (i : Fin 3) := nativeTerminalRoot (g:=G) (os:=os) B ⟨(roots i).val,hh.2 (roots i).property⟩
    ∑ u : EffectiveScopedBase G os B ban,
      ((PriorityClockLaw.clockMeasure clockMeasure)
        (tetraExteriorRejectedMarkEvent (seed_disabled_catalog_eligible all G T₀) seed V.val ban
          (Fintype.equivFin _) (Fintype.equivFin _) q r t u)).toReal
  else 0

def actualTetraDisabledOrdinaryPrefixMass (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (roots : Fin 3→↑(tetraNamedSeed V.val)) (t : Fin 3→ℝ) : ℝ :=
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  ∑ h∈Q.outcomes,Q.weight h*actualTetraDisabledOrdinaryLossAtPrefix n T₀ V roots t h

set_option maxHeartbeats 10000000 in
theorem eventually_real_tetra_disabled_ordinary_exterior_loss :
    ∀ᶠ n : ℕ in atTop,∀ (T₀ : Offer) (V : Fin n→TetraNativeV n)
      (roots : ∀ i,Fin 3→↑(tetraNamedSeed (V i).val)) (t : Fin n→Fin 3→ℝ),
      (∑ i : Fin n,actualTetraDisabledOrdinaryPrefixMass n T₀ (V i) (roots i) (t i))≤(n:ℝ)^(-9/4:ℝ) := by
  classical
  filter_upwards [eventually_native_tetra_disabled_exterior_actual_prefix_sum,eventually_real_integer_tetra_disabled_ordinary_host,
    eventually_canonical_native_C4_handoff] with n hSum hHost hPhys
  intro T₀ V roots t
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let Q := prefixLaw all H g
  have hG (h : PrefixTrace H) (hh : traceGood (nativeC4Strong n) 0 g h) :
      NativeTerminalEndpoint n nativeC4CutA all (host g h) := by
    have hEnd : nativeC4Strong n H (host g h) := by
      simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hh
    exact (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  let cfg (i : Fin n) : TetraDisabledOrdinaryActualCfg n T₀ (V i) := fun h =>
    if hh : traceGood (nativeC4Strong n) 0 g h ∧ tetraNamedSeed (V i).val⊆(host g h).toFinset then
      some (Classical.choose (hHost (host g h) T₀ (V i) (hG h hh.1) hh.2 (roots i) (t i)))
    else none
  refine le_trans ?_ (hSum T₀ V cfg)
  apply Finset.sum_le_sum
  intro i _
  unfold actualTetraDisabledOrdinaryPrefixMass nativeTetraDisabledOrdinaryPrefixMass
  dsimp only
  apply Finset.sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  unfold actualTetraDisabledOrdinaryLossAtPrefix
  dsimp only
  by_cases hGood : traceGood (nativeC4Strong n) 0 g h
  · by_cases hSeed : tetraNamedSeed (V i).val⊆(host g h).toFinset
    · have hOK := And.intro hGood hSeed
      have hChosen := Classical.choose_spec (hHost (host g h) T₀ (V i) (hG h hGood) hSeed (roots i) (t i))
      simp only [dite_eq_left hOK,tetraExteriorPrefixMarkerEvent,cfg]
      rw [dite_eq_left hOK]
      refine le_of_eq (Finset.sum_congr rfl (fun u _=>?_))
      have hRootEq := funext hChosen.1
      have hGood' : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h := hGood
      rw [hChosen.2,hRootEq,ite_eq_left hGood']
    · have hNo : ¬(traceGood (nativeC4Strong n) 0 g h ∧
          tetraNamedSeed (V i).val⊆(host g h).toFinset) := fun p=>hSeed p.2
      change ¬(traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
        tetraNamedSeed (V i).val⊆(host (physicalCompleteGraph n) h).toFinset) at hNo
      simp only [dite_eq_right hNo]
      exact Finset.sum_nonneg (fun _ _=>ENNReal.toReal_nonneg)
  · have hNo : ¬(traceGood (nativeC4Strong n) 0 g h ∧
        tetraNamedSeed (V i).val⊆(host g h).toFinset) := fun p=>hGood p.1
    change ¬traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h at hGood
    change ¬(traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
      tetraNamedSeed (V i).val⊆(host (physicalCompleteGraph n) h).toFinset) at hNo
    simp only [dite_eq_right hNo,tetraExteriorPrefixMarkerEvent,ite_eq_right hGood,measure_empty,
      ENNReal.toReal_zero,Finset.sum_const_zero,le_refl]

end
end JSP960.TrueFourCycle
