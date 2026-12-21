module

public import CriticalQueryActualLateNativeGrowingStoppedMode0795
public import CriticalQueryActualLateNativeStoppedHoleVarianceGate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM
open scoped Topology
noncomputable section

set_option maxHeartbeats 2500000 in
theorem native_stopped_mode_0795_raw_roster_gate (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let L := √(nativeFIFOSpectralScale n)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*q-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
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
  have hPower := eventual_const_rpow_absorption (c:=2) (show (1/4000:ℝ)<1/2000 by norm_num)
  filter_upwards [native_stopped_mode_0795_raw_roster ε hε,hPower,eventually_ge_atTop (1:ℕ)] with n hV hPower hn
  intro z r
  dsimp only
  intro hRaw h
  have hPair : nativeFIFOHostBad n (nativeFIFOCap n (1/4000)) z=false ∧
      terminalHostSignedGramBad n (ε/192) z=false := Bool.or_eq_false_iff.mp h
  obtain ⟨hD,hS,hC⟩ := native_fifo_host_gate_extract z hPair.1
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hA : 1≤(n:ℝ)^(1/4000:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hB : (nativeFIFOCap n (1/4000):ℝ)<(n:ℝ)^(1/4000:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hCap : (nativeFIFOCap n (1/4000):ℝ)≤(n:ℝ)^(1/2000:ℝ) := by linarith only [hPower,hA,hB]
  exact hV z r hRaw hD hS hPair.2 (fun x y=>(hC x y).trans hCap)

#print axioms native_stopped_mode_0795_raw_roster_gate
end
end JSP960.CriticalQuery.FixedSample

