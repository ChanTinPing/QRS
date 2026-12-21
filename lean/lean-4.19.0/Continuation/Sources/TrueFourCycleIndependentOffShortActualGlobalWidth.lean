module

public import TrueFourCycleIndependentOffShortActualGlobalRootRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- The actual local transported width at the concrete retained
roster. There is no independent root term in this sector. -/
def offShortActualTransportWidth (N d L : ℕ) (v h : ℝ) (G : Graph) : ℝ :=
  (N:ℝ)^v*degreeGateNormHorizon h*(∑ m∈range (2*L+1),
    (degreeGateNormHorizon h)^m*(∑ f : CutEdge G,|offShortActualLocalField N d L G h m f|))

theorem off_short_actual_global_width_from_literal_readout {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop, ∀ i G,offDeepWheelGood N i G →
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      ∀ (d B L J : ℕ) (base : Offer)
        (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial : ℝ),
      0≤degreeGateNormHorizon h → 0≤degreeGateModelQ h 1 →
      offNativeAbsoluteSignedRows N d G (offShortActualAllRootRoster N d B L J G base) dial≤
        degreeGateModelQ h 1*offShortActualTransportWidth N d L v h G +
        ∑ e : CutEdge G, |offShortActualRootRelativeDebt N d B L J G base e hSort dial h+
          offShortActualRootRelaxationDebt N d B L J G base e hSort h+
          offShortActualRootKernelTail N d L J G h e| := by
  filter_upwards [off_short_actual_same_root_signed_bound hv] with N hN
  intro i G hG h d B L J base hSort dial hS hq
  have hBound := hN i G hG d B L J base hSort dial hS hq
  refine le_trans ?_ hBound
  unfold offNativeAbsoluteSignedRows
  rw [←Finset.sum_attach]
  rw [Finset.univ_eq_attach]
  apply Finset.sum_le_sum
  intro e _
  rw [off_short_actual_global_row_is_original N d B L J G base e hSort dial,abs_mul]
  norm_num only [Nat.ofNat_pos,abs_of_pos]
  have h := abs_nonneg (offShortActualOneOrientedRow N d B L J G base e hSort dial)
  linarith

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
