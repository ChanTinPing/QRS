module

public import CriticalQueryActualLateNativeCriticalCompactWindow
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRawEndpoint
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

/-- Outside one negligible actual terminal-host event, the full labelled
sample comparison holds for every sample size in a compact critical window.
The whole integer size may be chosen after inspecting that terminal host. -/
theorem native_0795_compact_tuned_window_tv (u v ε : ℝ) (hε : 0<ε) :
    ∃ b : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
        b n z=false →
        ∀ (d : Fin n) (k : ℕ), nativeDensityTunedSize n z u≤k →
          k≤nativeDensityTunedSize n z v →
        let G := terminalSampleHost n z
        let q := nativeActualTerminalQ n z
        ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
          EventTVBound (nativeHostHoleLabelledLaw G univ k hk d).mass
            (nativeERResidualLabelledLaw k q hq h1).mass ε := by
  obtain ⟨b₀,hb₀,hTop⟩ := native_0795_compact_tuned_window_tv_given_energy u v ε hε
  let D := nativeTunedEnergyBad (159/200)
  let b : (n : ℕ)→OriginalRank n→Bool := fun n z=>b₀ n z || D n z
  have hD : Tendsto (fun n=>prob (nativeRankSampleLaw n) (D n)) atTop (𝓝 0) :=
    degree_gate_proved_actual_tuned_energy (a:=canonicalBFLError) (v:=canonicalBFLGamma/2000000)
      (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
      (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
      (by norm_num [canonicalBFLGamma,canonicalBFLM])
      (by norm_num [canonicalBFLGamma,canonicalBFLM])
      ⟨0,1,2,by decide,by decide⟩
  have hSum := hb₀.add hD
  rw [zero_add] at hSum
  have hN0 (n : ℕ) : 0≤prob (nativeRankSampleLaw n) (b n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  have hFail : Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall hN0) (Eventually.of_forall fun n=>finite_prob_or_bound _ _ _)
  refine ⟨b,hFail,?_⟩
  filter_upwards [hTop] with n h nZ hZ d k hl hu
  obtain ⟨h₀,h₁⟩ := Bool.or_eq_false_iff.mp hZ
  exact h nZ h₀ h₁ d k hl hu

#print axioms native_0795_compact_tuned_window_tv

end
end JSP960.CriticalQuery.FixedSample
