module

public import CriticalQueryActualLateNativeUniformPaddedSigned
public import CriticalQueryActualLateNativeSubcriticalNominalRate
@[expose] public section

/-! Fixed nominal edge probability can be used uniformly at polynomially
smaller sample sizes. This is not nominal-rate replacement at the
critical sample size. -/
namespace JSP960.CriticalQuery.FixedSample
open Real Finset Filter Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 3700000 in
theorem native_0795_subcritical_uniform_nominal_density_tv (β ε : ℝ)
    (hβ : (1:ℝ)/81920<β) (hε : 0<ε) :
    ∃ bad : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,bad n z=false →
        ∀ (d : Fin n) (k : ℕ),(k:ℝ)≤(n:ℝ)^(1/2-β) →
          let G := terminalSampleHost n z
          let q := nativeNominalQ n
          ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
            EventTVBound (nativeHostHoleLabelledLaw G univ k hk d).mass
              (nativeERResidualLabelledLaw k q hq h1).mass ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_uniform_padded_critical_tv 0 (ε/2) (by positivity)
  let bad (n : ℕ) (z : OriginalRank n) :=
    b n z || (terminalHostDegreeBad n z || nativeActualEdgePolynomialBad n z)
  have hSum := hb.add (terminal_host_degree_bad_tendsto.add native_actual_terminal_edge_polynomial_tail)
  simp only [add_zero] at hSum
  have hN0 (n : ℕ) : 0≤prob (nativeRankSampleLaw n) (bad n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  have hB (n : ℕ) : prob (nativeRankSampleLaw n) (bad n) ≤
      prob (nativeRankSampleLaw n) (b n)+
        (prob (nativeRankSampleLaw n) (terminalHostDegreeBad n)+
          prob (nativeRankSampleLaw n) (nativeActualEdgePolynomialBad n)) :=
    (finite_prob_or_bound _ _ _).trans (add_le_add_right (finite_prob_or_bound _ _ _) _)
  refine ⟨bad,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall hN0) (Eventually.of_forall hB),?_⟩
  let γ := Real.exp (-128)/2
  have hγ : 0<γ := by unfold γ; positivity
  have hω : 0<β-1/81920 := sub_pos.mpr hβ
  have hL := ((tendsto_rpow_neg_atTop hω).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul (48/γ)
  rw [mul_zero] at hL
  filter_upwards [hTV,native_nominal_size_in_critical_corridor 0 (1/6) (by norm_num),
    native_terminal_critical_q_corridor,native_nominal_veto_large_eventually,
    eventually_ge_atTop (64:ℕ),hL.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))] with
      n hTV hR hCorr hLarge hn hTail
  intro z hz d k hk G q
  obtain ⟨hA,hDG,hEG⟩ : b n z=false ∧ terminalHostDegreeBad n z=false ∧
    nativeActualEdgePolynomialBad n z=false := by simpa only [bad,Bool.or_eq_false_iff] using hz
  let N := (n:ℝ)
  let R := √N
  let D := FixedRawHostWindow.mean G
  let p := nativeActualTerminalQ n z
  have hn1 : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<N := zero_lt_one.trans_le hn1
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  have hr3 : 3≤R := by
    apply (sq_le_sq₀ (by norm_num) hR0.le).mp
    rw [Real.sq_sqrt hn0.le]
    have h : (64:ℝ)≤N := by unfold N; exact_mod_cast hn
    linarith only [h]
  have hkR : (k:ℝ)≤R := hk.trans (by
    rw [show R=N^(1/2:ℝ) from Real.sqrt_eq_rpow _]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hβ]))
  have hkNom : k≤nativeNominalCriticalSize n 0 := by exact_mod_cast hkR.trans hR.1
  obtain ⟨hFit,hp,hp1,hT⟩ := hTV z hA d k hkNom
  have hpU : p≤2/R := (hCorr z hDG).2
  have hV := native_sparse_tf_veto_positive k p R hp hp1 hr3 (hkR.trans (by linarith only [hR0]))
    hpU hLarge
  obtain ⟨hq0,hqU⟩ := native_nominal_q_corridor n hn
  have hq : 0<q := (by positivity : 0<1/(2*R)).trans_le hq0
  have hq1 : q<1 := hqU.trans_lt (by norm_num)
  have hRef := native_tf_reference_density_change_tv k p q γ hp hp1 hq hq1 hγ hV
  have hD : |D-nativeDegreeScale n|≤6*N^(1/4+1/81920:ℝ) :=
    native_actual_mean_bias_polynomial n (by omega) z hEG
  have hDebt := native_nominal_density_debt_with_width n k D hn
  have hh : 4*(k:ℝ)*|D-nativeDegreeScale n| *N^(-(3/4):ℝ) ≤
      24*N^(-(β-1/81920):ℝ) := by
    have h0 : 0≤4*N^(1/2-β) := by positivity
    have h1 : 4*(k:ℝ)≤4*N^(1/2-β) := mul_le_mul_of_nonneg_left hk (by norm_num)
    calc
      _≤ (4*N^(1/2-β))*(6*N^(1/4+1/81920:ℝ))*N^(-(3/4):ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 hD (abs_nonneg _) h0) (Real.rpow_nonneg hn0.le _)
      _=24*(N^(1/2-β)*N^(1/4+1/81920:ℝ)*N^(-(3/4):ℝ)) := by ring
      _=_ := by
        rw [←Real.rpow_add hn0 (1/2-β) (1/4+1/81920:ℝ),←Real.rpow_add hn0]
        congr 2
        ring
  have hRefSmall : 2*√((k.choose 2:ℝ)*(p-q)^2/(q*(1-q)))/γ≤ε/2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hDebt.trans hh) (by norm_num))
      hγ.le).trans ?_
    change (48/γ)*N^(-(β-1/81920):ℝ)≤ε/2 at hTail
    convert hTail using 1
    ring
  refine ⟨hFit,hq,hq1,?_⟩
  rw [native_er_uniform_relabel_is_same_TF_law] at hT ⊢
  intro E
  exact (eventTVBound_triangle hT hRef E).trans (by linarith only [hRefSmall])

#print axioms native_0795_subcritical_uniform_nominal_density_tv
end
end JSP960.CriticalQuery.FixedSample

