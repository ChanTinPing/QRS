module

public import CriticalQueryActualLateNativeDropVeto
public import CriticalQueryActualLateNativeSubcriticalNominalSigned
@[expose] public section

/-! The veto does not survive below a vanishing fraction of the
critical width. Singly calibrated q_G and fixed q_0 are kept separate. -/
namespace JSP960.CriticalQuery.FixedSample
open Real Finset Filter Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem native_sparse_triangle_veto_width_bill (k : ℕ) (q R : ℝ) (hq : 0≤q)
    (hqU : q≤2/R) :
    (k.choose 3:ℝ)*q^3≤8*((k:ℝ)/R)^3 := by
  have hk : (k.choose 3:ℝ)≤(k:ℝ)^3 := by exact_mod_cast Nat.choose_le_pow k 3
  refine (mul_le_mul hk (pow_le_pow_left₀ hq hqU _) (by positivity) (by positivity)).trans_eq ?_
  rw [div_pow,div_pow]
  ring

set_option maxHeartbeats 5000000 in
theorem native_0795_vanishing_width_actual_rate_plain_er (cap : ℕ→ℕ)
    (hCap : Tendsto (fun n=>(cap n:ℝ)/√(n:ℝ)) atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    ∃ bad : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,bad n z=false →
        ∀ (d : Fin n) (k : ℕ), k≤cap n →
          let G := terminalSampleHost n z
          let q := nativeActualTerminalQ n z
          ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
            EventTVBound (nativeHostHoleLabelledLaw G univ k hk d).mass
              (nativeERPlainOrdinalLaw k q hq h1).mass ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_uniform_padded_critical_tv 0 (ε/2) (by positivity)
  let bad (n : ℕ) (z : OriginalRank n) := b n z || terminalHostDegreeBad n z
  have hSum := hb.add terminal_host_degree_bad_tendsto
  rw [add_zero] at hSum
  have hB0 (n : ℕ) : 0≤prob (nativeRankSampleLaw n) (bad n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  refine ⟨bad,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall hB0) (Eventually.of_forall fun n=>finite_prob_or_bound _ _ _),?_⟩
  have hDebt := (hCap.pow 3).const_mul 8
  simp only [zero_pow (by decide : 3≠0),mul_zero] at hDebt
  filter_upwards [hTV,native_nominal_size_in_critical_corridor 0 (1/6) (by norm_num),
    native_terminal_critical_q_corridor,eventually_ge_atTop (64:ℕ),
    hDebt.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity)),
    hCap.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num))] with n hTV hR hCorr hn hDebt hCap
  intro z hz d k hk G q
  obtain ⟨hA,hDG⟩ := Bool.or_eq_false_iff.mp hz
  have hR0 : 0<√(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hPop : (cap n:ℝ)≤√(n:ℝ) := by simpa only [one_mul] using (div_le_iff₀ hR0).mp hCap
  have hkNom : k≤nativeNominalCriticalSize n 0 := by
    have h : (k:ℝ)≤(cap n:ℝ) := by exact_mod_cast hk
    exact_mod_cast h.trans (hPop.trans hR.1)
  obtain ⟨hFit,hq,hq1,hT⟩ := hTV z hA d k hkNom
  have hqU : q≤2/√(n:ℝ) := (hCorr z hDG).2
  have hS : (k.choose 3:ℝ)*q^3≤ε/2 := by
    refine (native_sparse_triangle_veto_width_bill k q (√(n:ℝ)) hq.le hqU).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 3) (by norm_num)).trans hDebt
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hR0.le
  refine ⟨hFit,hq,hq1,?_⟩
  rw [native_er_uniform_relabel_is_same_TF_law] at hT
  intro E
  exact (eventTVBound_triangle hT (native_tf_to_plain_er_tv k q hq hq1) E).trans (by linarith only [hS])

set_option maxHeartbeats 3500000 in
theorem native_0795_subcritical_uniform_plain_nominal_er (β ε : ℝ)
    (hβ : (1:ℝ)/81920<β) (hε : 0<ε) :
    ∃ bad : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,bad n z=false →
        ∀ (d : Fin n) (k : ℕ),(k:ℝ)≤(n:ℝ)^(1/2-β) →
          let G := terminalSampleHost n z
          let q := nativeNominalQ n
          ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
            EventTVBound (nativeHostHoleLabelledLaw G univ k hk d).mass
              (nativeERPlainOrdinalLaw k q hq h1).mass ε := by
  obtain ⟨bad,hBad,hTV⟩ := native_0795_subcritical_uniform_nominal_density_tv β (ε/2) hβ (by positivity)
  refine ⟨bad,hBad,?_⟩
  have hβ0 : 0<β := by linarith only [hβ]
  have hL := (((tendsto_rpow_neg_atTop hβ0).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).pow 3).const_mul (8:ℝ)
  simp only [zero_pow (by decide : 3≠0),mul_zero] at hL
  filter_upwards [hTV,eventually_ge_atTop (64:ℕ),
    hL.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))] with n hTV hn hL
  intro z hz d k hk G q
  obtain ⟨hFit,hq,hq1,hT⟩ := hTV z hz d k hk
  have hN0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hR0 : 0<√(n:ℝ) := Real.sqrt_pos.mpr hN0
  have hqU : q≤2/√(n:ℝ) := native_nominal_rate_upper_by_inv_sqrt n hn
  have hk' : (k:ℝ)/√(n:ℝ)≤(n:ℝ)^(-β) := by
    rw [Real.sqrt_eq_rpow]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hN0 _)).mpr
    rw [←Real.rpow_add hN0,show -β+1/2=1/2-β by ring]
    exact hk
  have hS : (k.choose 3:ℝ)*q^3≤ε/2 :=
    (native_sparse_triangle_veto_width_bill k q (√(n:ℝ)) hq.le hqU).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk' 3) (by norm_num)).trans hL)
  refine ⟨hFit,hq,hq1,?_⟩
  rw [native_er_uniform_relabel_is_same_TF_law] at hT
  intro E
  exact (eventTVBound_triangle hT (native_tf_to_plain_er_tv k q hq hq1) E).trans (by linarith only [hS])

#print axioms native_0795_vanishing_width_actual_rate_plain_er
#print axioms native_0795_subcritical_uniform_plain_nominal_er
end
end JSP960.CriticalQuery.FixedSample

