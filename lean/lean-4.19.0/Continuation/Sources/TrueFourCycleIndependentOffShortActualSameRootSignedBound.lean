module

public import TrueFourCycleIndependentOffShortActualRootReadoutExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- No hypothetical signed field identification is needed here:
apply actual negative transport to the literal readout equality. -/
theorem off_short_actual_same_root_signed_bound {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let S := degreeGateNormHorizon h
      let q := degreeGateModelQ h 1
      ∀ (d B L J : ℕ) (base : Offer)
        (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial : ℝ),
      0≤S → 0≤q →
      (∑ e : CutEdge G, |2*offShortActualOneOrientedRow N d B L J G base e hSort dial|) ≤
        q*((N:ℝ)^v*S*(∑ m∈range (2*L+1),S^m*
          (∑ f : CutEdge G, |offShortActualLocalField N d L G h m f|)))+
        ∑ e : CutEdge G, |offShortActualRootRelativeDebt N d B L J G base e hSort dial h+
          offShortActualRootRelaxationDebt N d B L J G base e hSort h+
          offShortActualRootKernelTail N d L J G h e| := by
  filter_upwards [off_short_actual_signed_field_join hv] with N hN
  intro i G hG h S q d B L J base hSort dial hS hq
  let ρ (e : CutEdge G) :=
    offShortActualRootRelativeDebt N d B L J G base e hSort dial h+
    offShortActualRootRelaxationDebt N d B L J G base e hSort h+
    offShortActualRootKernelTail N d L J G h e
  have hRead (e : CutEdge G) := off_short_actual_root_readout_exact N d B L J G base e hSort dial h
  have hBound := hN i G hG (2*L+1) (offShortActualRootField N d L G)
    (offShortActualLocalField N d L G h) ρ
    (fun e=>2*offShortActualOneOrientedRow N d B L J G base e hSort dial)
    q (∑ e,|ρ e|) hS hq le_rfl
  refine (hBound ?_).trans_eq ?_
  · intro e
    simpa [offShortActualRootField,offShortActualInfiniteKernelRow,ρ,sub_eq_add_neg,mul_neg] using hRead e
  · simp [offShortActualRootField,ρ,S,h]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
