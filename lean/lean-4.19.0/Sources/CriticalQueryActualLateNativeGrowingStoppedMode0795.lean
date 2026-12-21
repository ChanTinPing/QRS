module

public import CriticalQueryActualLateNativeStoppedModeCodegree
public import CriticalQueryActualLateNativeGrowingStoppedHoleVariance
public import CriticalQueryActualLateNativeGrowingStoppedPhysicalMode
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM
open scoped Topology
noncomputable section

set_option maxHeartbeats 2500000 in
theorem native_stopped_mode_0795_raw_roster (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let L := √(nativeFIFOSpectralScale n)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*q-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    terminalHostDegreeBad n z=false → nativeFIFOSpectralBad n z=false →
    terminalHostSignedGramBad n (ε/192) z=false →
    (∀ x y,codegreeOff G x y≤(n:ℝ)^(1/2000:ℝ)) →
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
  filter_upwards [native_stopped_physical_mode_raw_roster (159/200) ε ε
    (by norm_num) (by norm_num) hε hε.le,native_stopped_hole_variance_0795_raw_roster ε hε,
    eventually_ge_atTop (1:ℕ)] with n hMode hV hn
  intro z r
  dsimp only
  intro hRaw hG hS hGram hB hU j hr hj w hw hStop
  let C := nativeFIFOCap n ((1-(159/200:ℝ))/4)
  have hSize : (n:ℝ)^(1/2000:ℝ)≤C := by
    have hh : (1:ℝ)≤n := by exact_mod_cast hn
    exact (Real.rpow_le_rpow_of_exponent_le hh (by norm_num :
      (1/2000:ℝ)≤(1-(159/200:ℝ))/4)).trans (Nat.le_ceil _)
  have hc : nativeFIFOCodegreeBad n C z=false := by
    cases he : nativeFIFOCodegreeBad n C z
    · rfl
    · obtain ⟨x,y,hxy⟩ := (t4ClassicalBit_iff _).mp he
      exact (not_lt_of_ge ((hB x y).trans hSize) hxy).elim
  have hGate : nativeFIFOHostBad n C z=false := by simp [nativeFIFOHostBad,hG,hS,hc]
  obtain ⟨v,hv,hvU,hvE⟩ := hV z r hRaw hG hS hGram hB hU j hr hj w hw hStop
  obtain ⟨lam,ψ,h⟩ := hMode z r hRaw hGate hU j hr hj w hw hStop v hv hvU hvE
  exact ⟨v,lam,ψ,hv,hvU,h⟩

#print axioms native_stopped_mode_0795_raw_roster
end
end JSP960.CriticalQuery.FixedSample

