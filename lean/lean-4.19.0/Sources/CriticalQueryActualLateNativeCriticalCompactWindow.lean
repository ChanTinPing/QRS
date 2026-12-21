module

public import CriticalQueryActualLateNativeTunedRestrictionCost
public import CriticalQueryActualLateNativeCriticalTunedComplete
@[expose] public section

/-! One larger critical comparison certifies every smaller integer
sample size in a compact density-tuned window, even if the particular
size is chosen as a function of the terminal host. There is no claim
that a prescribed nominal sqrt(2n) centre lies in that window. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem native_density_tuned_subrange_width (n : ℕ) (z : OriginalRank n)
    (u v : ℝ) (hu : 0<nativeDensityTunedSize n z u)
    (k : ℕ) (hk : nativeDensityTunedSize n z u≤k) (hk' : k≤nativeDensityTunedSize n z v) :
    (((nativeDensityTunedSize n z v)-k:ℕ):ℝ)≤
      (v-u)*(√(n:ℝ))^(2/3:ℝ)+1 := by
  let A := ((n:ℝ)-1)/FixedRawHostWindow.mean (terminalSampleHost n z)
  let R := (√(n:ℝ))^(2/3:ℝ)
  let r := nativeDensityTunedSize n z v
  let l := nativeDensityTunedSize n z u
  have hl : l=⌊A+u*R⌋₊ := rfl
  have hr : r=⌊A+v*R⌋₊ := rfl
  have hr0 : 0<r := hu.trans_le (hk.trans hk')
  have hV : (r:ℝ)≤A+v*R := Nat.floor_le (Nat.pos_of_floor_pos (hr ▸ hr0)).le
  have hU : A+u*R<(l:ℝ)+1 := by rw [hl]; exact Nat.lt_floor_add_one _
  have hk₀ : (l:ℝ)≤k := by exact_mod_cast hk
  change ((r-k:ℕ):ℝ)≤_
  rw [Nat.cast_sub hk']
  change (r:ℝ)-(k:ℝ)≤(v-u)*R+1
  nlinarith only [hU,hV,hk₀]

set_option maxHeartbeats 6800000 in
theorem native_0795_compact_tuned_window_tv_given_energy (u v ε : ℝ) (hε : 0<ε) :
    ∃ b : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (b n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
        b n z=false → nativeTunedEnergyBad (159/200) n z=false →
        ∀ (d : Fin n) (k : ℕ), nativeDensityTunedSize n z u≤k →
          k≤nativeDensityTunedSize n z v →
        let G := terminalSampleHost n z
        let q := nativeActualTerminalQ n z
        ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
          EventTVBound (nativeHostHoleLabelledLaw G univ k hk d).mass
            (nativeERResidualLabelledLaw k q hq h1).mass ε := by
  obtain ⟨b₀,hb₀,hTop⟩ := native_0795_density_tuned_labelled_tv_given_energy v (ε/2) (by positivity)
  let b : (n : ℕ)→OriginalRank n→Bool := fun n z=>b₀ n z || terminalHostDegreeBad n z
  have hD : Tendsto (fun n=>prob (nativeRankSampleLaw n) (terminalHostDegreeBad n)) atTop (𝓝 0) :=
    terminal_host_degree_bad_tendsto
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
  have hSmall := ((native_sqrt_negative_power_tendsto (-1/3) (by norm_num)).const_mul (2*(v-u+1)))
  rw [mul_zero] at hSmall
  filter_upwards [hTop,native_density_tuned_window_eventually u (1/6) (by norm_num),
    native_density_tuned_window_eventually v (1/6) (by norm_num),
    (native_sqrt_negative_power_tendsto (-1/6) (by norm_num)).eventually
      (eventually_le_nhds (show (0:ℝ)<1/4 by norm_num)),
    hSmall.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity)),eventually_ge_atTop (1:ℕ)] with n hTop hLo hHi hLambda hGap hn
  intro z hp hU d k hk hk' G q
  obtain ⟨hp₀,hpD⟩ := Bool.or_eq_false_iff.mp hp
  obtain ⟨hr,hq,h1,hTV⟩ := hTop z hp₀ hU d
  let R := √(n:ℝ)
  let r := nativeDensityTunedSize n z v
  let S := (univ : Finset (Fin n))
  have hR : 0<R := by unfold R; exact Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hR1 : 1≤R := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hn)
  have hrl : R≤(r:ℝ) := (hHi z hpD).1
  have hr0 : 0<r := Nat.cast_pos.mp (hR.trans_le hrl)
  have hlu : 0<nativeDensityTunedSize n z u := Nat.cast_pos.mp (hR.trans_le (hLo z hpD).1)
  have hkU : k≤S.card := hk'.trans hr
  have hμ : (r:ℝ)*q≤5/4 := by
    have h := (abs_le.mp (hHi z hpD).2.2.2).2
    rw [show (-1/3:ℝ)+1/6= -1/6 by norm_num] at h
    change (r:ℝ)*q-1≤R^(-1/6:ℝ) at h
    have hLambda' : R^(-1/6:ℝ)≤1/4 := hLambda
    linarith only [h,hLambda']
  let e := Fin.castLEEmb hk'
  letI : Fintype (Fin r↪↥S) := Fintype.ofFinite _
  letI : Fintype (Fin k↪↥S) := Fintype.ofFinite _
  letI : Nonempty (Fin r↪↥S) :=
    ⟨(Fin.castLEEmb (show r≤Fintype.card ↥S from by simpa only [Fintype.card_coe] using hr)).trans
       (Fintype.equivFin ↥S).symm.toEmbedding⟩
  letI : Nonempty (Fin k↪↥S) := ⟨e.trans (Classical.choice inferInstance)⟩
  have hA := eventTVBound_pushMass hTV (readEnumerationPairs e)
  change EventTVBound (mapLaw (nativeHostHoleLabelledLaw G S r hr d) (readEnumerationPairs e)).mass
    (mapLaw (nativeERResidualLabelledLaw r q hq h1) (readEnumerationPairs e)).mass (ε/2) at hA
  rw [native_labelled_host_restriction_exact G S hkU hr d e, native_er_uniform_relabel_is_same_TF_law] at hA
  have hB := native_reference_roster_restriction_small_cost hr0 e q hq h1 hμ
  have hCost : 2*((r-k:ℕ):ℝ)/(r:ℝ)≤ε/2 := by
    have hWidth : ((r-k:ℕ):ℝ)≤(v-u)*R^(2/3:ℝ)+1 :=
      native_density_tuned_subrange_width n z u v hlu k hk hk'
    have hBig : ((r-k:ℕ):ℝ)≤(v-u+1)*R^(2/3:ℝ) := by
      have hOne := Real.one_le_rpow hR1 (show (0:ℝ)≤2/3 by norm_num)
      linarith only [hOne,hWidth]
    refine (div_le_div_of_nonneg_left (by positivity) hR hrl).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBig (by norm_num)) hR.le).trans ?_
    have hEq : 2*((v-u+1)*R^(2/3:ℝ))/R=2*(v-u+1)*R^(-1/3:ℝ) := by
      rw [show (-1:ℝ)/3=2/3-1 by norm_num,Real.rpow_sub hR,Real.rpow_one]
      ring
    exact hEq.le.trans hGap
  refine ⟨hkU,hq,h1,?_⟩
  rw [native_er_uniform_relabel_is_same_TF_law]
  intro E
  exact (eventTVBound_triangle hA hB E).trans (by linarith only [hCost])

#print axioms native_0795_compact_tuned_window_tv_given_energy
end
end JSP960.CriticalQuery.FixedSample

