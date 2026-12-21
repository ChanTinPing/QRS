module

public import CriticalQueryActualLateNativeStoppedModeCodegree
public import CriticalQueryActualLateNativeStoppedHoleVarianceGate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM
open scoped Topology
noncomputable section

set_option maxHeartbeats 2500000 in
theorem native_tuned_stopped_mode_0795_gate (t ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let L := √(nativeFIFOSpectralScale n)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    nativeRMSHostBad n ε z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let d := forestActualMeanDegree H G
      ∃ v lam : ℝ, ∃ ψ : H→ℝ, 0≤v ∧ v≤ε*R^(2*(a-1)) ∧
        NativePhysicalHoleMode G H L d v lam ψ ∧
        |(F.quota:ℝ)*lam/(H.card:ℝ)-(F.quota:ℝ)*q|≤ε*R^(a-1) ∧
        R^(a-1)/128≤1-(F.quota:ℝ)*lam/(H.card:ℝ) ∧
        1-(F.quota:ℝ)*lam/(H.card:ℝ)≤(9/2)*R^(a-1) := by
  filter_upwards [native_tuned_stopped_physical_mode (159/200) t ε ε
    (by norm_num) (by norm_num) hε hε.le,native_tuned_stopped_hole_variance_0795_gate t ε hε,
    eventually_ge_atTop (1:ℕ)] with n hMode hV hn
  intro z
  dsimp only
  intro h hU j hr hj w hw hStop
  have hPair : nativeFIFOHostBad n (nativeFIFOCap n (1/4000)) z=false ∧
      terminalHostSignedGramBad n (ε/192) z=false := Bool.or_eq_false_iff.mp h
  have hGate := native_fifo_host_gate_exponent_mono hn z
    (by norm_num : (1/4000:ℝ)≤(1-(159/200:ℝ))/4) hPair.1
  obtain ⟨v,hv,hvU,hvE⟩ := hV z h hU j hr hj w hw hStop
  obtain ⟨lam,ψ,hh⟩ := hMode z hGate hU j hr hj w hw hStop v hv hvU hvE
  exact ⟨v,lam,ψ,hv,hvU,hh⟩

#print axioms native_tuned_stopped_mode_0795_gate
end
end JSP960.CriticalQuery.FixedSample
