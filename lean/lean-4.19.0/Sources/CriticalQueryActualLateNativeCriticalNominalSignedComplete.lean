module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassFinish
@[expose] public section

/-! In the true random triangle-deletion process a deterministic critical-size
sample has the same labelled adjacency law, in asymptotic total variation,
as the triangle-free binomial reference using the actual terminal density. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology
noncomputable section

theorem native_0795_nominal_size_actual_density_tv (t : ℝ) :
    let k := fun (n : ℕ) (_ : OriginalRank n)=>nativeNominalCriticalSize n t
    Tendsto (fun n=>halfMassL1 (nativeAdaptiveActualMixture k n) (nativeAdaptiveReferenceMixture k n))
      atTop (𝓝 0) :=
  native_0795_nominal_size_actual_density_tv_given_edge_precision t degree_gate_true_terminal_edge_precision

theorem native_0795_uniform_deletion_nominal_critical (t : ℝ) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ E : NativeQueryCanvas n→Prop,
      |nativeLiteralCanvasProbability n
        (fun g=>nativeLiteralFixedSizeActual n g (nativeNominalCriticalSize n t)) E -
       nativeLiteralCanvasProbability n
        (fun g=>nativeLiteralFixedSizeReference n g (nativeNominalCriticalSize n t)) E|≤ε :=
  native_0795_uniform_deletion_nominal_critical_given_edge_precision t degree_gate_true_terminal_edge_precision

theorem native_0795_quenched_nominal_critical (t ε : ℝ) (hε : 0<ε) :
    ∃ b : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
        b n z=false →
        ∀ d : Fin n,
          let k := nativeNominalCriticalSize n t
          let G := terminalSampleHost n z
          let q := nativeActualTerminalQ n z
          ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
            EventTVBound (nativeHostHoleLabelledLaw G univ k hk d).mass
              (nativeERResidualLabelledLaw k q hq h1).mass ε :=
  native_0795_quenched_nominal_critical_given_edge_precision t ε hε degree_gate_true_terminal_edge_precision

#print axioms native_0795_nominal_size_actual_density_tv
#print axioms native_0795_uniform_deletion_nominal_critical
#print axioms native_0795_quenched_nominal_critical

end
end JSP960.CriticalQuery.FixedSample
