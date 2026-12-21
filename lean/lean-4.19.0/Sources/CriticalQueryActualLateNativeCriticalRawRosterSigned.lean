module

public import CriticalQueryActualLateNativeGrowingCyclicPGWResidualComplete
public import CriticalQueryActualLateNativeCriticalSignedComplete
@[expose] public section

/-! Whole labelled quenched adjacency at every admissible roster simultaneously.
The exceptional host gate is independent of the chosen roster. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

private theorem moving_rank_bad_nonneg (n : ℕ) (b : OriginalRank n→Bool) :
    0≤prob (nativeRankSampleLaw n) b := by
  unfold prob
  exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
    (by unfold bit; split <;> norm_num)

private theorem moving_rank_bad_or_limit (b c : (n : ℕ)→OriginalRank n→Bool)
    (hb : Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0))
    (hc : Tendsto (fun n=>prob (nativeRankSampleLaw n) (c n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (fun z=>b n z || c n z)) atTop (𝓝 0) := by
  have h := hb.add hc
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun n=>moving_rank_bad_nonneg n _))
    (Eventually.of_forall (fun n=>finite_prob_or_bound (nativeRankSampleLaw n) (b n) (c n)))


set_option maxHeartbeats 5500000 in
theorem native_0795_raw_roster_critical_tv (ε : ℝ) (hε : 0<ε) :
    ∃ b : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n, b n z=false →
        ∀ (r : ℕ) (d : Fin n),
        let G := terminalSampleHost n z
        let q := nativeActualTerminalQ n z
        let R := √(n:ℝ)
        (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
          |(r:ℝ)*q-1|≤R^(-1/3+nativeCriticalEnergyTolerance (159/200))) →
        ∃ hr : r≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
          EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
            (nativeERResidualLabelledLaw r q hq h1).mass ε := by
  let a : ℝ := 159/200
  obtain ⟨η,hη,e,he,hR⟩ := native_0795_stopped_residual_labelled_tv_raw_roster (ε/2) (by positivity)
  obtain ⟨γ,ξ,E,hγe,_,hξ,hE,hB⟩ := native_true_critical_whole_labelled_adjacency_conditional
    a (by norm_num [a]) (by norm_num [a])
  let j := fun n=>nativeFIFOHostBad n (nativeFIFOCap n ξ)
  let u := fun n=>nativeRMSHostBad n η
  let v := fun n=>nativeRMSHostBad n e
  let w := fun n=>nativeRMSHostBad n 1
  let p := fun n=>terminalHostP3Bad n e
  let c := nativeCyclicTraceBad
  let m := nativeTunedEnergyBad a
  let b := fun n z=>j n z || (u n z || (v n z || (w n z || (p n z || (c n z || m n z)))))
  have hM : Tendsto (fun n=>prob (nativeRankSampleLaw n) (m n)) atTop (𝓝 0) := by
    have hs := native_0795_actual_terminal_energy_small
    change Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)) atTop (𝓝 0)
    simpa only [nativeTunedEnergyBad,native_critical_energy_gate_at_0795] using hs
  have hb : Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) :=
    moving_rank_bad_or_limit j _ (native_fifo_joint_host_gate_tendsto ξ hξ)
      (moving_rank_bad_or_limit u _ (native_RMS_host_gate_tendsto η hη)
        (moving_rank_bad_or_limit v _ (native_RMS_host_gate_tendsto e he)
          (moving_rank_bad_or_limit w _ (native_RMS_host_gate_tendsto 1 (by norm_num))
            (moving_rank_bad_or_limit p _ (terminal_host_p3_bad_tendsto he)
              (moving_rank_bad_or_limit c m native_cyclic_trace_bad_tendsto hM)))))
  refine ⟨b,hb,?_⟩
  filter_upwards [hR,hB,native_tuned_horizon_eventually a (by norm_num [a]),
    hE.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))] with n hR hB hT hSmall
  intro z hz r d G q R hRaw
  have hRpos : 0<R := Real.sqrt_pos.mpr (by exact_mod_cast d.isLt.pos)
  have hr0 : 0<r := Nat.cast_pos.mp (hRpos.trans_le hRaw.1)
  let dR : Fin r := ⟨0,hr0⟩
  have hr : r≤(univ : Finset (Fin n)).card := by
    simpa only [card_univ,Fintype.card_fin] using hRaw.2.2.1
  obtain ⟨hj,hu,hv,hw,hp,hc,hm⟩ : j n z=false ∧ u n z=false ∧ v n z=false ∧
      w n z=false ∧ p n z=false ∧ c n z=false ∧ m n z=false := by
    change (j n z || (u n z || (v n z || (w n z || (p n z || (c n z || m n z))))))=false at hz
    simpa only [Bool.or_eq_false_iff] using hz
  have hEnergy := native_tuned_energy_gate_extract a n z hm
  have hEnergy' := hEnergy
  rw [←hγe] at hEnergy'
  have hWin := hRaw.2.2.2
  change |(r:ℝ)*q-1|≤R^(-1/3+nativeCriticalEnergyTolerance a) at hWin
  rw [←hγe] at hWin
  obtain ⟨hq,h1,hComp⟩ := hB z hj r (nativeDensityTunedHorizon n a) hr d dR
    hRaw.1 hRaw.2.1 hT.1 hT.2 hWin hEnergy'
  have hRes := hR z r hRaw hu hv hw hp hc hEnergy hr d hq h1
  have h₁ := hComp (ε/2) (by positivity) hRes
  rw [←native_er_uniform_relabel_is_same_TF_law] at h₁
  exact ⟨hr,hq,h1,fun B=>(h₁ B).trans (by linarith only [hSmall])⟩

#print axioms native_0795_raw_roster_critical_tv
end
end JSP960.CriticalQuery.FixedSample

