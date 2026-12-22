module

-- Unverified source: common actual prefix and all real readout horizons.
public import TrueFourCycleNativeConeHorizonContinuous
public import TrueFourCycleNativeTetraHorizonContinuous
public import TrueFourCycleNativeConnectedTimeMeasurable
@[expose] public section

/-! The connected effective reference keeps the same real first-root
mean. Its neutral second term uses the deterministic rotated horizon
map, including the passive parameter zero. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem native_raw_physical_marginal_continuousAt (S : Finset Offer) (g : Graph)
    (e : Edge) (t : ℝ) : ContinuousAt (rawResourceMarginal S g e) t := by
  let μ : Measure (S→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let F (s : ℝ) (x : S→ℝ) := offSurvival S.toList (rosterClock S x) g e s
  have hNo : ∀ᵐ x ∂μ,∀ i,x i≠t := by
    rw [ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : S=>clockMeasure) i t
  change ContinuousAt (fun s=>∫ x,F s x ∂μ) t
  apply native_marked_integral_continuousAt_of_local_agreement μ F t
    (fun s=>measurable_offSurvival_array S g e s) 1
  · intro s x
    exact pind_abs_le_one _
  · filter_upwards [hNo] with x hx
    have hc : ∀ᶠ s in 𝓝 t,∀ i : S,(s<x i ↔ t<x i) := by
      rw [Filter.eventually_all]
      intro i
      exact (native_marked_deterministic_threshold_locally_constant (x i) t (hx i)).mono
        (fun _ hs=>hs.2)
    filter_upwards [hc] with s hs
    have hOrder : openedOrder S.toList (rosterClock S x) s =
        openedOrder S.toList (rosterClock S x) t := by
      unfold openedOrder
      congr 1
      apply List.filter_congr
      intro U hU
      have hu := Finset.mem_toList.mp hU
      simp only [rosterClock,dite_eq_left hu]
      exact Bool.decide_congr (by simpa only [not_lt] using not_congr (hs ⟨U,hu⟩))
    unfold F offSurvival
    rw [hOrder]

theorem native_disabled_first_mean_continuousAt (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (h : PrefixTrace (lowerCommonSteps n)) (t : Fin 3→ℝ) :
    ContinuousAt (fun s=>nativeDisabledFirstMeanAtPrefix n T roots s h) t := by
  classical
  unfold nativeDisabledFirstMeanAtPrefix
  dsimp only
  split
  · simp_rw [physicalRootFunction_mean]
    exact ContinuousAt.comp' (f:=fun k : Fin 3→ℝ=>k 0) (x:=t)
      (native_raw_physical_marginal_continuousAt _ _ _ (t 0))
      (continuous_apply (0 : Fin 3)).continuousAt
  · exact continuousAt_const

theorem eventually_native_effective_half_brace_continuousAt_below_two :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer)
      (r : Fin 3→{e // e∈faceEdges T}) (hr : Function.Injective r)
      (h : PrefixTrace (lowerCommonSteps n)) (w : Fin 3→ℝ), (∀ i,w i<2) →
      ContinuousAt (fun s=>∑ C∈nativeOwnedCoreRoster n (nativeTerminalDepth n),
        nativeEffectiveHalfBraceAtPrefix n T r hr s h C) w := by
  classical
  filter_upwards [eventually_native_canonical_effective_cone_time_continuousAt] with n hCone
  intro T r hr h w hw
  apply tendsto_finsetSum
  intro C _
  cases C with
  | cone v L xs => exact hCone T L v xs r h w hw
  | tetra z => exact native_tetra_canonical_time_continuousAt_below_two n T z r hr h w hw

theorem eventually_native_effective_connected_continuousAt_below_two :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer)
      (roots : Fin 3→{e // e∈faceEdges T}) (hi : Function.Injective roots)
      (h : PrefixTrace (lowerCommonSteps n)) (t : Fin 3→ℝ), (∀ i,t i<2) →
      ContinuousAt (fun s=>nativeEffectiveConnectedAtPrefix n T roots hi s h) t := by
  classical
  filter_upwards [eventually_native_effective_half_brace_continuousAt_below_two] with n hHalf
  intro T roots hi h t ht
  have hn : Continuous nativeNeutralHorizons := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_apply (1 : Fin 3)
    · exact continuous_apply (2 : Fin 3)
    · exact continuous_const
  have ht' (j : Fin 3) : nativeNeutralHorizons t j<2 := by
    fin_cases j
    · exact ht 1
    · exact ht 2
    · norm_num [nativeNeutralHorizons]
  exact (hHalf T roots hi h t ht).add ((native_disabled_first_mean_continuousAt n T roots h t).mul
    ((hHalf T (roots∘nativeNeutralRootPerm) (hi.comp nativeNeutralRootPerm.injective) h
      (nativeNeutralHorizons t) ht').comp hn.continuousAt))

#print axioms eventually_native_effective_connected_continuousAt_below_two
end
end JSP960.TrueFourCycle
