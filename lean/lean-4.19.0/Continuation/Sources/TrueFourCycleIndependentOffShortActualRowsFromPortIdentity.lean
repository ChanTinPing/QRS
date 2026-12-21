module

public import TrueFourCycleIndependentOffShortInjectiveActualFromPortCosts
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory NormedSpace JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- Apply the signed trunk after restoring the literal root readout.
Only the signed row vectors, not individual marks, are absolute-valued. -/
theorem off_short_actual_rows_from_port_readout {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop, ∀ i G,offDeepWheelGood N i G →
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let S := degreeGateNormHorizon h
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ h=> (Finset.mem_filter.mp h).2
      let K (u : ℝ) : Matrix (CutEdge G) (CutEdge G) ℝ := fun e f =>
        (exp ℝ ((-(S-u)) • physicalTransition G T hw h)) (Pi.single f 1) e
      ∀ (M d : ℕ) (A : Finset DegreeGateHostMarkedObject) (b q : ℝ)
        (R L : ℕ→CutEdge G→ℝ) (ρ : CutEdge G→ℝ),
        0≤S → 0≤q →
        (∀ e : CutEdge G,
          (∑ z∈A.filter (fun z=>z.1=e.val),degreeGateNativeMarkedCoefficient N d G 1 b z) =
          q*((∑ m∈range M,(-S)^m*R m e)-
            ∫ u in (0:ℝ)..S,∑ f,K u e f*(∑ m∈range M,(-u)^m*L m f))+ρ e) →
        (∑ e : CutEdge G,|(∑ z∈A.filter (fun z=>z.1=e.val),
          degreeGateNativeMarkedCoefficient N d G 1 b z)|) ≤
          q*((∑ m∈range M,S^m*(∑ e,|R m e|))+
            (N:ℝ)^v*S*(∑ m∈range M,S^m*(∑ e,|L m e|)))+∑ e,|ρ e| := by
  filter_upwards [off_short_actual_signed_field_join hv] with N hN
  intro i G hG h S T hw K M d A b q R L ρ hS hq hRead
  exact hN i G hG M R L ρ _ q (∑ e,|ρ e|) hS hq le_rfl hRead

end
end JSP960.TrueFourCycle
