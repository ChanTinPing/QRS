module

public import TrueFourCycleNativeConnectedSourceAssembly
public import TrueFourCycleNativeEffectiveCanonicalTime
public import TrueFourCycleNativeEffectiveTetraTime
public import TrueFourCycleNormalizedGate
@[expose] public section

/-! The complete physical and effective connected-source functions
are measurable in the three deterministic horizons, for every
fixed accepted prefix and fixed seed. This makes the averaged
error usable in a joint time integral. -/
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

theorem native_physical_variable_root_measurable {X : Type*} [MeasurableSpace X]
    {d : ℕ} {S : Finset Offer} (label : Fin d≃S) (G : Graph) (e : Edge)
    (t : X→ℝ) (ht : Measurable t) :
    Measurable (fun z : X×(Fin d→ℝ)=>physicalRootFunction label G e (t z.1) z.2) := by
  let k (z : X×(Fin d→ℝ)) (j : S) := z.2 (label.symm j)
  let c (z : X×(Fin d→ℝ)) := rosterClock S (k z)
  have hk : Measurable k := measurable_pi_lambda k
    (fun j=>(measurable_pi_apply (label.symm j)).comp measurable_snd)
  have hC (u : Offer) : Measurable (fun z=>c z u) :=
    (measurable_rosterClock S u).comp hk
  have hT : Measurable (t∘Prod.fst : X×(Fin d→ℝ)→ℝ) := ht.comp measurable_fst
  exact measurable_scan_two_lists S.toList c (t∘Prod.fst) (t∘Prod.fst) hC hT hT
    (fun L _=>pind (e∈(scan G L).1))

theorem native_disabled_first_mean_measurable_time (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (h : PrefixTrace (lowerCommonSteps n)) :
    Measurable (fun t : Fin 3→ℝ=>nativeDisabledFirstMeanAtPrefix n T roots t h) := by
  classical
  unfold nativeDisabledFirstMeanAtPrefix
  dsimp only
  split
  · simp_rw [physicalRootFunction_mean]
    exact (rawResourceMarginal_measurable_time _ _ _).comp (measurable_pi_apply 0)
  · exact measurable_const

theorem native_disabled_connected_measurable_time (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (h : PrefixTrace (lowerCommonSteps n)) :
    Measurable (fun t : Fin 3→ℝ=>nativeDisabledConnectedAtPrefix n T roots t h) := by
  classical
  let G := host (physicalCompleteGraph n) h
  let S := OfferType (seedDisabledCatalog (physicalCompleteOffers n) G T)
  let d := Fintype.card S
  let lab : Fin d≃S := (Fintype.equivFin _).symm
  let P : Measure (Fin d→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure P := by unfold P PriorityClockLaw.clockMeasure; infer_instance
  let F (i : Fin 3) (z : (Fin 3→ℝ)×(Fin d→ℝ)) :=
    physicalRootFunction lab G (roots i).val (z.1 i) z.2
  have hF (i : Fin 3) : Measurable (F i) :=
    native_physical_variable_root_measurable lab G (roots i).val
      (fun t : Fin 3→ℝ=>t i) (measurable_pi_apply i)
  unfold nativeDisabledConnectedAtPrefix
  dsimp only
  split
  · unfold rootTripleConnected rootMean
    exact ((((hF 0).mul (hF 1)).mul (hF 2)).stronglyMeasurable.integral_prod_right' (ν:=P)).measurable.sub
      ((((hF 0).stronglyMeasurable.integral_prod_right' (ν:=P)).measurable.mul
        ((hF 1).stronglyMeasurable.integral_prod_right' (ν:=P)).measurable).mul
        ((hF 2).stronglyMeasurable.integral_prod_right' (ν:=P)).measurable)
  · exact measurable_const

theorem eventually_native_effective_connected_measurable_time :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (roots : Fin 3→{e // e∈faceEdges T})
      (hi : Function.Injective roots) (h : PrefixTrace (lowerCommonSteps n)),
      Measurable (fun t : Fin 3→ℝ=>nativeEffectiveConnectedAtPrefix n T roots hi t h) := by
  classical
  filter_upwards [eventually_native_canonical_effective_cone_time_measurable] with n hTime
  intro T roots hi h
  have hC (r : Fin 3→{e // e∈faceEdges T}) (hr : Function.Injective r) (C : OwnedMarkedCore) :
      Measurable (fun t : Fin 3→ℝ=>nativeEffectiveHalfBraceAtPrefix n T r hr t h C) := by
    cases C with
    | cone v L xs => exact hTime T L v xs r h
    | tetra z => exact native_tetra_canonical_time_measurable n T z r hr h
  have hNeutral : Measurable (nativeNeutralHorizons : (Fin 3→ℝ)→Fin 3→ℝ) := by
    apply measurable_pi_lambda
    intro j
    fin_cases j
    · exact measurable_pi_apply 1
    · exact measurable_pi_apply 2
    · exact measurable_const
  unfold nativeEffectiveConnectedAtPrefix
  dsimp only
  exact (Finset.measurable_sum _ (fun C _=>hC roots hi C)).add
    ((native_disabled_first_mean_measurable_time n T roots h).mul
      (Finset.measurable_sum _ (fun C _=>(hC (roots∘nativeNeutralRootPerm)
        (hi.comp nativeNeutralRootPerm.injective) C).comp hNeutral)))

end
end JSP960.TrueFourCycle
