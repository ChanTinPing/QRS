module

public import CriticalQueryActualLateNativeCyclicPGWResidualComplete
public import CriticalQueryActualLateNativeAnnealedAdjacency
@[expose] public section

/-! The conditional true-host result no longer assumes an averaged
residual comparison. Only the explicit polynomial terminal degree
energy is not a verified high-probability guard. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

private theorem rank_bad_nonneg (n : ℕ) (b : OriginalRank n→Bool) :
    0≤prob (nativeRankSampleLaw n) b := by
  unfold prob
  exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
    (by unfold bit; split <;> norm_num)

private theorem rank_bad_or_limit (b c : (n : ℕ)→OriginalRank n→Bool)
    (hb : Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0))
    (hc : Tendsto (fun n=>prob (nativeRankSampleLaw n) (c n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (fun z=>b n z || c n z)) atTop (𝓝 0) := by
  have h := hb.add hc
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun n=>rank_bad_nonneg n _))
    (Eventually.of_forall (fun n=>finite_prob_or_bound (nativeRankSampleLaw n) (b n) (c n)))

theorem native_cyclic_trace_bad_tendsto :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeCyclicTraceBad n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ=> (n:ℝ)^(-nativeFIFOSpectralEta)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop nativeFIFOSpectralEta_pos).comp tendsto_natCast_atTop_atTop
  have h' := h.const_mul (7*nativeFIFOSpectralC)
  rw [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall (fun n=>rank_bad_nonneg n _)) native_cyclic_trace_gate_small

set_option maxHeartbeats 4600000 in
theorem native_0795_density_tuned_labelled_tv_given_energy (t ε : ℝ) (hε : 0<ε) :
    ∃ b : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
        b n z=false → nativeTunedEnergyBad (159/200) n z=false →
        ∀ d : Fin n,
        let G := terminalSampleHost n z
        let r := nativeDensityTunedSize n z t
        let q := nativeActualTerminalQ n z
        ∃ hr : r≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
          EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
            (nativeERResidualLabelledLaw r q hq h1).mass ε := by
  obtain ⟨η,hη,e,he,hR⟩ := native_0795_stopped_residual_labelled_tv t (ε/2) (by positivity)
  obtain ⟨γ,ξ,E,hγe,_,hξ,hE,hB⟩ := native_critical_adjacency_at_density_tuned_size
    (159/200) t (by norm_num) (by norm_num)
  let j := fun n=>nativeFIFOHostBad n (nativeFIFOCap n ξ)
  let u := fun n=>nativeRMSHostBad n η
  let v := fun n=>nativeRMSHostBad n e
  let w := fun n=>nativeRMSHostBad n 1
  let p := fun n=>terminalHostP3Bad n e
  let c := nativeCyclicTraceBad
  let b := fun n z=>j n z || (u n z || (v n z || (w n z || (p n z || c n z))))
  have hP : Tendsto (fun n=>prob (nativeRankSampleLaw n) (p n)) atTop (𝓝 0) :=
    terminal_host_p3_bad_tendsto he
  have hb : Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) :=
    rank_bad_or_limit j _ (native_fifo_joint_host_gate_tendsto ξ hξ)
      (rank_bad_or_limit u _ (native_RMS_host_gate_tendsto η hη)
        (rank_bad_or_limit v _ (native_RMS_host_gate_tendsto e he)
          (rank_bad_or_limit w _ (native_RMS_host_gate_tendsto 1 (by norm_num))
            (rank_bad_or_limit p c hP native_cyclic_trace_bad_tendsto))))
  refine ⟨b,hb,?_⟩
  filter_upwards [hR,hB,hE.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))] with n hR hB hSmall
  intro z hz hU d G r q
  obtain ⟨hj,hu,hv,hw,hp,hc⟩ : j n z=false ∧ u n z=false ∧ v n z=false ∧
      w n z=false ∧ p n z=false ∧ c n z=false := by
    change (j n z || (u n z || (v n z || (w n z || (p n z || c n z)))))=false at hz
    simpa only [Bool.or_eq_false_iff] using hz
  have hEnergy := native_tuned_energy_gate_extract (159/200) n z hU
  have hEnergy' := hEnergy
  rw [←hγe] at hEnergy'
  obtain ⟨hr,hq,h1,hComp⟩ := hB z hj d hEnergy'
  have hRes := hR z hu hv hw hp hc hEnergy hr d hq h1
  have h₁ := hComp (ε/2) (by positivity) hRes
  rw [←native_er_uniform_relabel_is_same_TF_law] at h₁
  exact ⟨hr,hq,h1,fun B=>(h₁ B).trans (by linarith only [hSmall])⟩

#print axioms native_0795_density_tuned_labelled_tv_given_energy
end
end JSP960.CriticalQuery.FixedSample

