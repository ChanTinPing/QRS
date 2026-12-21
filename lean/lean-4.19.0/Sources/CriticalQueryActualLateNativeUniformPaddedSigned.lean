module

public import CriticalQueryActualLateNativeUniformPadding
public import CriticalQueryActualLateNativeCriticalNominalSignedComplete
public import CriticalQueryActualLateNativeTunedMaskedAdjacency
@[expose] public section

/-! One quenched comparison for all block sizes from zero to a
deterministically centered critical size. Each smaller reference is
direct ER on its own roster conditioned triangle-free. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4100000 in
theorem native_0795_uniform_padded_critical_tv (t ε : ℝ) (hε : 0<ε) :
    ∃ bad : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,bad n z=false →
        ∀ (d : Fin n) (k : ℕ),k≤nativeNominalCriticalSize n t →
          let G := terminalSampleHost n z
          let q := nativeActualTerminalQ n z
          ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
            EventTVBound (nativeHostHoleLabelledLaw G univ k hk d).mass
              (nativeERResidualLabelledLaw k q hq h1).mass ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_quenched_nominal_critical t (ε/2) (by positivity)
  let b' (n : ℕ) (z : OriginalRank n) := b n z || terminalHostDegreeBad n z
  have hSum := hb.add terminal_host_degree_bad_tendsto
  rw [add_zero] at hSum
  have hPos (n : ℕ) : 0≤prob (nativeRankSampleLaw n) (b' n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  have hDebt : Tendsto (fun n=>prob (nativeRankSampleLaw n) (b' n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall hPos) (Eventually.of_forall fun n=>finite_prob_or_bound _ _ _)
  refine ⟨b',hDebt,?_⟩
  filter_upwards [hTV,native_nominal_size_in_critical_corridor t (1/6) (by norm_num),
    native_nominal_veto_large_eventually,terminal_host_degree_radius_small (1/32) (by norm_num),
    eventually_ge_atTop (64:ℕ),native_visible_mask_projection_error_vanishes.eventually
      (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))] with n hTV hSize hLarge hRad hn hErr
  intro z hz d k hk G q
  obtain ⟨h₁,h₂⟩ := Bool.or_eq_false_iff.mp hz
  let R := √(n:ℝ)
  let r := nativeNominalCriticalSize n t
  let S : Finset (Fin n) := univ
  obtain ⟨hr,hq,h1,hS⟩ := hTV z h₁ d
  have hkU : k≤S.card := hk.trans hr
  have hrU : (r:ℝ)≤2*R := hSize.2.1
  have hN : (64:ℝ)≤n := by exact_mod_cast hn
  have hr3 : 3≤R := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith only [hN]
  let D := FixedRawHostWindow.mean G
  obtain ⟨hDL,hDU⟩ := native_tuned_mean_slack n z (by omega) h₂ hRad
  have hDL' : 0≤D := by change 2/3*R≤D at hDL; linarith only [hr3,hDL]
  have hDU' : D≤R := by change D≤3/4*R at hDU; linarith only [hr3,hDU]
  have hQ2 := (native_integer_reference_rate_bounds R D r (by linarith only [hr3]) hDL' hDU'
    (Nat.cast_nonneg _) hrU).2.1
  rw [show R^2=(n:ℝ) from Real.sq_sqrt (Nat.cast_nonneg n)] at hQ2
  let e := Fin.castLEEmb hk
  letI : Fintype (Fin r↪↥S) := Fintype.ofFinite _
  letI : Fintype (Fin k↪↥S) := Fintype.ofFinite _
  letI : Nonempty (Fin r↪↥S) :=
    ⟨(Fin.castLEEmb (show r≤Fintype.card ↥S from by simpa only [Fintype.card_coe] using hr)).trans
       (Fintype.equivFin ↥S).symm.toEmbedding⟩
  letI : Nonempty (Fin k↪↥S) := ⟨e.trans (Classical.choice inferInstance)⟩
  rw [native_er_uniform_relabel_is_same_TF_law] at hS
  have hC := native_true_induced_padding_two_replica_tv G S hkU hr d e q R (ε/2)
    hq h1 hr3 hrU hQ2 hLarge hS
  refine ⟨hkU,hq,h1,?_⟩
  rw [native_er_uniform_relabel_is_same_TF_law]
  intro E
  have he : Real.exp 128*√(22016/R)≤ε/2 := hErr
  exact (hC E).trans (by linarith only [he])

#print axioms native_0795_uniform_padded_critical_tv
end
end JSP960.CriticalQuery.FixedSample

