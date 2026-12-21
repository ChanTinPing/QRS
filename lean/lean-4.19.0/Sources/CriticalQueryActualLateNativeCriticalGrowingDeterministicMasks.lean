module

public import CriticalQueryActualLateNativeCriticalGrowingLiteralSigned
@[expose] public section

/-! Exact deterministic-mask comparison from the original deletion
process, including all subrosters below the nominal critical width. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 2400000 in
theorem native_growing_nominal_sample_cap_upper :
    ∀ᶠ n : ℕ in atTop, (nativeGrowingNominalSampleCap n:ℝ)≤2*√(n:ℝ) := by
  have hSmall : ∀ᶠ n : ℕ in atTop, (n:ℝ)^((1/10240:ℝ)+1/3)≤(n:ℝ)^(1/2:ℝ) :=
    (eventual_const_rpow_absorption (c:=1) (show (1/10240:ℝ)+1/3<1/2 by norm_num)).mono
      (fun _ h=>by simpa only [one_mul] using h)
  filter_upwards [hSmall,eventually_ge_atTop (4:ℕ)] with n hSmall hn
  let R := √(n:ℝ)
  let r := nativeGrowingNominalSampleCap n
  let t : ℝ := (n:ℝ)^(1/10240:ℝ)/8
  have ht0 : 0≤t := by unfold t; positivity
  have hNpos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hDegreeNonneg : 0≤nativeDegreeScale n := Real.sqrt_nonneg _
  have hSbound : 2*nativeDegreeScale n≤(3/2:ℝ)*R := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,show (nativeDegreeScale n)^2=(n:ℝ)/2 by
      unfold nativeDegreeScale; exact Real.sq_sqrt (by positivity),
      show R^2=(n:ℝ) from Real.sq_sqrt hNpos.le]
    linarith only [hNpos]
  have hTop : t*R^(2/3:ℝ)≤R/8 := by
    unfold t R
    rw [native_sqrt_power_to_population,show ((2/3:ℝ)/2)=1/3 by norm_num,Real.sqrt_eq_rpow]
    have hh := div_le_div_of_nonneg_right hSmall (show (0:ℝ)≤8 by norm_num)
    rw [Real.rpow_add hNpos] at hh
    linarith only [hh]
  have hrU : (r:ℝ)≤2*R := by
    change (⌊2*nativeDegreeScale n+t*R^(2/3:ℝ)⌋₊:ℝ)≤_
    have hFloor := Nat.floor_le (show 0≤2*nativeDegreeScale n+t*R^(2/3:ℝ) by positivity)
    linarith only [hFloor,hSbound,hTop,Real.sqrt_nonneg (n:ℝ)]
  exact hrU

set_option maxHeartbeats 3400000 in
theorem native_0795_uniform_explicit_growing_padded_deterministic_mask_tv (ε : ℝ) (hε : 0<ε) :
    ∃ bad : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,bad n z=false →
        ∀ (d : Fin n) (k : ℕ),k≤nativeGrowingNominalSampleCap n →
        ∀ M : Finset (Finset (Fin k)), M⊆(univ : Finset (Fin k)).powersetCard 2 →
          let G := terminalSampleHost n z
          let q := nativeActualTerminalQ n z
          ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
            ∃ hM : 0<eventProb (bitField (E:=↥M) q hq.le h1.le) (nativeVisibleMaskGood univ M),
            EventTVBound (mapLaw (nativeHostHoleLabelledLaw G univ k hk d)
              (nativeAdjacencyMaskProjection M)).mass
              (nativeVetoNormalizedLaw (bitField (E:=↥M) q hq.le h1.le)
                (nativeVisibleMaskGood univ M) hM).mass ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_uniform_explicit_growing_padded_tv (ε/2) (by positivity)
  let bad (n : ℕ) (z : OriginalRank n) := b n z || terminalHostDegreeBad n z
  have hSum := hb.add terminal_host_degree_bad_tendsto
  rw [add_zero] at hSum
  have h0 (n : ℕ) : 0≤prob (nativeRankSampleLaw n) (bad n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  refine ⟨bad,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall h0) (Eventually.of_forall fun n=>finite_prob_or_bound _ _ _),?_⟩
  filter_upwards [hTV,native_terminal_critical_q_corridor,
    native_growing_nominal_sample_cap_upper,
    native_nominal_veto_large_eventually,eventually_ge_atTop (64:ℕ),
    native_visible_mask_projection_error_vanishes.eventually
      (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity))] with n hTV hCorr hSize hLarge hn hDebt
  intro z hz d k hk M hM G q
  obtain ⟨h₁,h₂⟩ := Bool.or_eq_false_iff.mp hz
  obtain ⟨hFit,hq,hq1,hT⟩ := hTV z h₁ d k hk
  let R := √(n:ℝ)
  have hR0 : 0≤R := Real.sqrt_nonneg _
  have hr3 : 3≤R := by
    apply (sq_le_sq₀ (by norm_num) hR0).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnR : (64:ℝ)≤n := by exact_mod_cast hn
    linarith only [hnR]
  have hkR : (k:ℝ)≤2*R := (by exact_mod_cast hk : (k:ℝ)≤(nativeGrowingNominalSampleCap n:ℝ)).trans hSize
  have hqU : q≤2/R := (hCorr z h₂).2
  obtain ⟨hPos,hRef⟩ := native_tf_reference_adjacency_mask k M hM q R hq hq1 hr3 hkR hqU hLarge
  rw [native_er_uniform_relabel_is_same_TF_law] at hT
  have hRead := eventTVBound_pushMass hT (nativeAdjacencyMaskProjection M)
  refine ⟨hFit,hq,hq1,hPos,?_⟩
  intro A
  have hErr : Real.exp 128*√(22016/R)≤ε/2 := hDebt
  exact (eventTVBound_triangle hRead hRef A).trans (by linarith only [hErr])

set_option maxHeartbeats 1800000 in
/-- If no triangle is completely visible in the deterministic mask,
the direct model for its reported bits is simply an independent product. -/
theorem native_0795_uniform_explicit_growing_padded_triangle_free_mask_tv (ε : ℝ) (hε : 0<ε) :
    ∃ bad : (n : ℕ)→OriginalRank n→Bool,
      Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,bad n z=false →
        ∀ (d : Fin n) (k : ℕ),k≤nativeGrowingNominalSampleCap n →
        ∀ M : Finset (Finset (Fin k)), M⊆(univ : Finset (Fin k)).powersetCard 2 →
        maskedVisibleTriangleRoster (triangleRoster (univ : Finset (Fin k))) M=∅ →
          let G := terminalSampleHost n z
          let q := nativeActualTerminalQ n z
          ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
            EventTVBound (mapLaw (nativeHostHoleLabelledLaw G univ k hk d)
              (nativeAdjacencyMaskProjection M)).mass (bitField (E:=↥M) q hq.le h1.le).mass ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_uniform_explicit_growing_padded_deterministic_mask_tv ε hε
  refine ⟨b,hb,hTV.mono ?_⟩
  intro n h z hz d k hk M hM hTriangle G q
  obtain ⟨hFit,hq,h1,hPos,hComp⟩ := h z hz d k hk M hM
  rw [native_triangle_free_mask_veto_is_iid k M q hq h1 hTriangle hPos] at hComp
  exact ⟨hFit,hq,h1,hComp⟩

#print axioms native_0795_uniform_explicit_growing_padded_deterministic_mask_tv
#print axioms native_0795_uniform_explicit_growing_padded_triangle_free_mask_tv
end
end JSP960.CriticalQuery.FixedSample


