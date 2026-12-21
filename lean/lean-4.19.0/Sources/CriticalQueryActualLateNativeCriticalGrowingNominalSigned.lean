module

public import CriticalQueryActualLateNativeCriticalGrowingRosterSigned
public import CriticalQueryActualLateNativeCriticalNominalSignedComplete
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.RemovalProcess
open scoped Classical Topology
noncomputable section

theorem native_nominal_exact_density_tuned_offset (n : ℕ) (hn : 4≤n)
    (z : OriginalRank n) (t C : ℝ)
    (hD : √(n:ℝ)/2≤FixedRawHostWindow.mean (terminalSampleHost n z))
    (hBias : |FixedRawHostWindow.mean (terminalSampleHost n z)-nativeDegreeScale n|≤C*(√(n:ℝ))^(2/3:ℝ)) :
    ∃ u : ℝ, |u-t|≤4*C+1 ∧
      nativeDensityTunedSize n z u=nativeNominalCriticalSize n t := by
  let x := (n:ℝ)
  let R := √x
  let S := nativeDegreeScale n
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let y := R^(2/3:ℝ)
  have hx : 4≤x := by unfold x; exact_mod_cast hn
  have hx0 : 0<x := by linarith only [hx]
  have hR0 : 0<R := Real.sqrt_pos.mpr hx0
  have hR2 : R^2=x := Real.sq_sqrt hx0.le
  have hRL : 2≤R := (Real.le_sqrt (by norm_num) hx0.le).mpr (by norm_num; exact hx)
  have hS0 : 0≤S := Real.sqrt_nonneg _
  have hS2 : S^2=x/2 := Real.sq_sqrt (by positivity)
  have hS : R/2≤S := by
    apply (sq_le_sq₀ (by positivity) hS0).mp
    rw [div_pow,hR2,hS2]
    linarith only [hx]
  have hD' : R/2≤D := hD
  have hD0 : 0<D := (by positivity : 0<R/2).trans_le hD'
  have hS' : 0<S := (by positivity : 0<R/2).trans_le hS
  have hy : 1≤y := Real.one_le_rpow (by linarith only [hRL]) (by norm_num)
  have hDS : x/4≤D*S := by
    have h := mul_le_mul hD' hS (show 0≤R/2 by positivity) hD0.le
    rw [←hR2]
    nlinarith only [h]
  have hFac : (x-1)/(D*S)≤4 := by
    apply (div_le_iff₀ (mul_pos hD0 hS')).mpr
    linarith only [hDS]
  have hI : 1/S≤1 := (div_le_iff₀ hS').mpr (by linarith only [hRL,hS])
  have hE : (x-1)/D-2*S=(x-1)/(D*S)*(S-D)-1/S := by
    have h0 : (x-1)/D=(x-1)/S+(x-1)/(D*S)*(S-D) := by
      field_simp [hD0.ne',hS'.ne']; ring
    have h1 : (x-1)/S-2*S= -1/S := by
      calc
        _ = (x-1-2*S^2)/S := by field_simp [hS'.ne']; ring
        _ = _ := by rw [hS2]; ring
    rw [h0]
    calc
      _ = ((x-1)/S-2*S)+(x-1)/(D*S)*(S-D) := by ring
      _ = _ := by rw [h1]; ring
  have hE' : |(x-1)/D-2*S|≤(4*C+1)*y := by
    rw [hE]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_sub_comm S,abs_of_nonneg (div_nonneg (by linarith only [hx] : 0≤x-1) (mul_pos hD0 hS').le),
      abs_of_nonneg (show 0≤1/S by positivity)]
    have hB : |D-S|≤C*y := hBias
    have hT := mul_le_mul hFac hB (abs_nonneg _) (show (0:ℝ)≤4 by norm_num)
    linarith only [hT,hI,hy]
  have hy0 : 0<y := zero_lt_one.trans_le hy
  let u := t+(2*S-(x-1)/D)/y
  have hu : u-t=(2*S-(x-1)/D)/y := by unfold u; ring
  refine ⟨u,?_,?_⟩
  · rw [hu,abs_div,abs_of_pos hy0,abs_sub_comm]
    exact (div_le_iff₀ hy0).mpr hE'
  · unfold nativeDensityTunedSize nativeNominalCriticalSize
    change ⌊(x-1)/D+u*y⌋₊=⌊2*S+t*y⌋₊
    have heq : (x-1)/D+u*y=2*S+t*y := by unfold u; field_simp [hy0.ne']; ring
    rw [heq]


set_option maxHeartbeats 4500000 in
/-- Polynomially widening nominal size and a common negligible terminal-host
gate. The reference uses actual q_G, never nominal q. -/
theorem native_0795_nominal_growing_critical_labelled_tv (ε : ℝ) (hε : 0<ε) :
    ∃ b : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n, b n z=false →
        ∀ (t : ℝ), |t|≤(n:ℝ)^(1/10240:ℝ)/8 →
        ∀ (d : Fin n),
        let G := terminalSampleHost n z
        let q := nativeActualTerminalQ n z
        let r := nativeNominalCriticalSize n t
        ∃ hr : r≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
          EventTVBound (nativeHostHoleLabelledLaw G univ r hr d).mass
            (nativeERResidualLabelledLaw r q hq h1).mass ε := by
  obtain ⟨b₀,hb₀,hW⟩ := native_0795_explicit_growing_critical_labelled_tv ε hε
  let b (n : ℕ) (z : OriginalRank n) := b₀ n z || (terminalHostDegreeBad n z || nativeNominalEdgeBiasBad 1 n z)
  have hPos (n : ℕ) : 0≤prob (nativeRankSampleLaw n) (b n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  have hDebt (n : ℕ) : prob (nativeRankSampleLaw n) (b n) ≤
      prob (nativeRankSampleLaw n) (b₀ n) +
        (prob (nativeRankSampleLaw n) (terminalHostDegreeBad n)+
          prob (nativeRankSampleLaw n) (nativeNominalEdgeBiasBad 1 n)) :=
    (finite_prob_or_bound _ _ _).trans (add_le_add_left (finite_prob_or_bound _ _ _) _)
  have hE := degree_gate_true_terminal_edge_precision 1 one_pos
  have hDebt0 := hb₀.add (terminal_host_degree_bad_tendsto.add hE)
  simp only [add_zero] at hDebt0
  refine ⟨b,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDebt0
    (Eventually.of_forall hPos) (Eventually.of_forall hDebt),?_⟩
  have h72 : ∀ᶠ n : ℕ in atTop, (72:ℝ)≤(n:ℝ)^(1/10240:ℝ) :=
    ((tendsto_rpow_atTop (show (0:ℝ)<1/10240 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 72)
  filter_upwards [hW,h72,eventually_ge_atTop (4:ℕ),
    terminal_host_degree_radius_small (1/32) (by norm_num)] with n hW h72 hn hRad
  intro z hz t ht d G q r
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
  obtain ⟨u,hShift,heq⟩ := native_nominal_exact_density_tuned_offset n hn z t 2 hD hBias
  have hu : |u|≤(n:ℝ)^(1/10240:ℝ)/4 := by
    calc
      _ = |(u-t)+t| := by ring_nf
      _ ≤ |u-t| + |t| := abs_add_le _ _
      _ ≤ _ := by linarith only [hShift,ht,h72]
  have h := hW z h1 u hu d
  dsimp only at h
  rw [heq] at h
  exact h

#print axioms native_nominal_exact_density_tuned_offset
#print axioms native_0795_nominal_growing_critical_labelled_tv
end
end JSP960.CriticalQuery.FixedSample

