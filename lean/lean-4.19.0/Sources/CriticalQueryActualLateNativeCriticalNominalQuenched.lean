module

public import CriticalQueryActualLateNativeCriticalNominalFromEdgeScale
public import CriticalQueryActualLateNativeCriticalCompactSignedComplete
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 2000000 in
/-- A single negligible terminal-host event suffices for the nominal
critical sample size; the conditional query is still calibrated at q_G. -/
theorem native_0795_quenched_nominal_critical_given_edge_precision (t ε : ℝ) (hε : 0<ε)
    (hM : nativeNominalEdgePrecision) :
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
              (nativeERResidualLabelledLaw k q hq h1).mass ε := by
  let u := t-(4*(2:ℝ)+1)
  let v := t+(4*(2:ℝ)+1)
  obtain ⟨b₀,hb₀,hW⟩ := native_0795_compact_tuned_window_tv u v ε hε
  let b (n : ℕ) (z : OriginalRank n) := b₀ n z || (terminalHostDegreeBad n z || nativeNominalEdgeBiasBad 1 n z)
  have hPos (n : ℕ) : 0≤prob (nativeRankSampleLaw n) (b n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  have hDebt (n : ℕ) : prob (nativeRankSampleLaw n) (b n) ≤
      prob (nativeRankSampleLaw n) (b₀ n) +
        (prob (nativeRankSampleLaw n) (terminalHostDegreeBad n)+
          prob (nativeRankSampleLaw n) (nativeNominalEdgeBiasBad 1 n)) :=
    (finite_prob_or_bound _ _ _).trans (add_le_add_right (finite_prob_or_bound _ _ _) _)
  have hDebt0 := hb₀.add (terminal_host_degree_bad_tendsto.add (hM 1 one_pos))
  simp only [add_zero] at hDebt0
  refine ⟨b,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDebt0
    (Eventually.of_forall hPos) (Eventually.of_forall hDebt),?_⟩
  filter_upwards [hW,eventually_ge_atTop (4:ℕ),
    terminal_host_degree_radius_small (1/32) (by norm_num)] with n hW hn hRad
  intro z hz d
  obtain ⟨h1,h2,h3⟩ : b₀ n z=false ∧ terminalHostDegreeBad n z=false ∧
      nativeNominalEdgeBiasBad 1 n z=false := by
    unfold b at hz
    simpa only [Bool.or_eq_false_iff] using hz
  have hBias : |FixedRawHostWindow.mean (terminalSampleHost n z)-nativeDegreeScale n|
      ≤2*(√(n:ℝ))^(2/3:ℝ) := by
    have hE := native_nominal_bias_bad_eq_edge_bias_bad n (by omega) z 2
    norm_num at hE
    rw [←hE] at h3
    simpa only [nativeNominalBiasBad,decide_eq_false_iff_not,not_lt] using h3
  have hDmin := (native_tuned_mean_slack n z (by omega) h2 hRad).1
  have hD : √(n:ℝ)/2≤FixedRawHostWindow.mean (terminalSampleHost n z) :=
    by linarith only [hDmin,Real.sqrt_nonneg (n:ℝ)]
  obtain ⟨hl,hu⟩ := native_nominal_centre_inside_shifted_window n hn z t 2 hD hBias
  exact hW z h1 d _ hl hu

#print axioms native_0795_quenched_nominal_critical_given_edge_precision
end
end JSP960.CriticalQuery.FixedSample

