module

public import CriticalQueryActualLateNativeCriticalRawRosterSigned
public import CriticalQueryActualLateNativeGrowingOffsetCorridor
@[expose] public section

/-! Explicit host-density-calibrated offset window. The raw detuning bound is
checked for all offsets on the same host; no fixed-t diagonalization is used. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Poissonization Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

theorem native_0795_energy_tolerance : nativeCriticalEnergyTolerance (159/200)=1/5120 := by
  norm_num [nativeCriticalEnergyTolerance]

set_option maxHeartbeats 3000000 in
theorem native_0795_explicit_growing_critical_labelled_tv (ε : ℝ) (hε : 0<ε) :
    ∃ b : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n, b n z=false →
        ∀ (t : ℝ), |t|≤(n:ℝ)^(1/10240:ℝ)/4 →
        ∀ (d : Fin n),
        let G := terminalSampleHost n z
        let q := nativeActualTerminalQ n z
        let r := nativeDensityTunedSize n z t
        ∃ hr : r≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
          EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
            (nativeERResidualLabelledLaw r q hq h1).mass ε := by
  obtain ⟨b,hb,hRaw⟩ := native_0795_raw_roster_critical_tv ε hε
  let dBad := terminalHostDegreeBad
  let c := fun n z=>b n z || dBad n z
  have hd : Tendsto (fun n=>prob (nativeRankSampleLaw n) (dBad n)) atTop (𝓝 0) :=
    terminal_host_degree_bad_tendsto
  have hc : Tendsto (fun n=>prob (nativeRankSampleLaw n) (c n)) atTop (𝓝 0) := by
    have h := hb.add hd
    rw [zero_add] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall (fun n=>by
        unfold prob
        exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
          (by unfold bit; split <;> norm_num)))
      (Eventually.of_forall (fun n=>finite_prob_or_bound (nativeRankSampleLaw n) (b n) (dBad n)))
  refine ⟨c,hc,?_⟩
  have h2 := eventual_const_rpow_absorption (c:=2)
    (show (1/10240:ℝ)+1/3<1/2 by norm_num)
  have h4 : ∀ᶠ n : ℕ in atTop, (4:ℝ)≤(n:ℝ)^(1/10240:ℝ) :=
    ((tendsto_rpow_atTop (show (0:ℝ)<1/10240 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4)
  filter_upwards [hRaw,h2,h4,eventually_ge_atTop (256:ℕ),
    terminal_host_degree_radius_small (1/32) (by norm_num)] with n hRaw h2 h4 hn hκ
  intro z hz t ht d G q r
  obtain ⟨hbz,hdz⟩ : b n z=false ∧ terminalHostDegreeBad n z=false :=
    Bool.or_eq_false_iff.mp hz
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hSize : 8*|t| *(n:ℝ)^(1/3:ℝ)≤(n:ℝ)^(1/2:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
      (Real.rpow_nonneg hN.le _)).trans ?_
    calc
      _ = 2*((n:ℝ)^(1/10240:ℝ)*(n:ℝ)^(1/3:ℝ)) := by ring
      _ ≤ _ := by rwa [←Real.rpow_add hN]
  have hErr : 2*(|t| +1)≤(√(n:ℝ))^(nativeCriticalEnergyTolerance (159/200)) := by
    rw [native_0795_energy_tolerance,native_sqrt_power_to_population,
      show ((1/5120:ℝ)/2)=1/10240 by norm_num]
    linarith only [ht,h4]
  exact hRaw z hbz r d (native_density_tuned_window_of_offset_bounds n z t
    (nativeCriticalEnergyTolerance (159/200)) hn hdz hκ hSize hErr)

#print axioms native_0795_explicit_growing_critical_labelled_tv
end
end JSP960.CriticalQuery.FixedSample

