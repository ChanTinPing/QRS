module

public import CriticalQueryActualLateNativeUniformPaddedSigned
@[expose] public section

/-! The fixed-window statements imply a genuinely expanding, but not
rate-quantified, supercritical offset. The chosen offset is deterministic. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

def nativeSlowCriticalTolerance (m : ℕ) : ℝ := ((m:ℝ)+1)⁻¹

theorem native_slow_critical_tolerance_tendsto :
    Tendsto nativeSlowCriticalTolerance atTop (𝓝 0) := by
  have h := (tendsto_atTop_add_const_right atTop 1
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop))
  exact tendsto_inv_atTop_zero.comp h

def NativePaddedCriticalGood (m : ℕ) (bad : (n : ℕ)→OriginalRank n→Bool) (n : ℕ) : Prop :=
  ∀ z : OriginalRank n,bad n z=false →
    ∀ (d : Fin n) (k : ℕ),k≤nativeNominalCriticalSize n (m:ℝ) →
      let G := terminalSampleHost n z
      let q := nativeActualTerminalQ n z
      ∃ hk : k≤(univ : Finset (Fin n)).card,∃ hq : 0<q,∃ h1 : q<1,
        EventTVBound (nativeHostHoleLabelledLaw G univ k hk d).mass
          (nativeERResidualLabelledLaw k q hq h1).mass (nativeSlowCriticalTolerance m)

set_option maxHeartbeats 1600000 in
theorem native_0795_slow_supercritical_below_any_diverging_cap
    (cap : ℕ→ℕ) (hCap : Tendsto cap atTop atTop) :
    ∃ t : ℕ→ℕ, Tendsto t atTop atTop ∧ (∀ n,t n≤cap n) ∧
      ∃ bad : (n : ℕ)→OriginalRank n→Bool,
        Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, NativePaddedCriticalGood (t n) bad n := by
  have hEach (m : ℕ) : ∃ b : (n : ℕ)→OriginalRank n→Bool, ∃ N : ℕ, ∀ n≥N,
      prob (nativeRankSampleLaw n) (b n)≤nativeSlowCriticalTolerance m ∧
        NativePaddedCriticalGood m b n := by
    have hE : 0<nativeSlowCriticalTolerance m := by unfold nativeSlowCriticalTolerance; positivity
    obtain ⟨b,hb,hTV⟩ := native_0795_uniform_padded_critical_tv (m:ℝ) (nativeSlowCriticalTolerance m) hE
    refine ⟨b,?_⟩
    exact eventually_atTop.1 ((hb.eventually (eventually_le_nhds hE)).and hTV)
  choose bs cut hcs using hEach
  let t (n : ℕ) := Nat.findGreatest (fun m=>cut m≤n) (cap n)
  have hT : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [hCap.eventually_ge_atTop m,eventually_ge_atTop (cut m)] with n hN hM
    exact Nat.le_findGreatest hN hM
  have hBound (n : ℕ) : t n≤cap n := Nat.findGreatest_le _
  let bad (n : ℕ) (z : OriginalRank n) := bs (t n) n z
  have hGood : ∀ᶠ n : ℕ in atTop, cut (t n)≤n := by
    filter_upwards [eventually_ge_atTop (cut 0)] with n h
    exact Nat.findGreatest_spec (P:=fun m=>cut m≤n) (Nat.zero_le (cap n)) h
  have hBill : Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (native_slow_critical_tolerance_tendsto.comp hT) ?_ ?_
    · apply Eventually.of_forall
      intro n
      unfold prob
      exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
        (by unfold bit; split <;> norm_num)
    · exact hGood.mono (fun n hn=>(hcs (t n) n hn).1)
  exact ⟨t,hT,hBound,bad,hBill,hGood.mono (fun n hn=>(hcs (t n) n hn).2)⟩

/-- One deterministic diverging offset that is also o(n^(1/6));
thus the extra vertices are o(sqrt(n)). -/
theorem native_0795_slow_supercritical_window :
    ∃ t : ℕ→ℕ, Tendsto t atTop atTop ∧
      Tendsto (fun n=>(t n:ℝ)*(n:ℝ)^(-(1/6):ℝ)) atTop (𝓝 0) ∧
      ∃ bad : (n : ℕ)→OriginalRank n→Bool,
        Tendsto (fun n=>prob (nativeRankSampleLaw n) (bad n)) atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, NativePaddedCriticalGood (t n) bad n := by
  let cap (n : ℕ) := ⌊(n:ℝ)^(1/12:ℝ)⌋₊
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hCap : Tendsto cap atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp hCast)
  obtain ⟨t,ht,hB,bad,hFail,hQ⟩ := native_0795_slow_supercritical_below_any_diverging_cap cap hCap
  refine ⟨t,ht,?_,bad,hFail,hQ⟩
  have hLimit := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/12 by norm_num)).comp hCast
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Eventually.of_forall fun n=>by positivity) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hCap' : (t n:ℝ)≤(n:ℝ)^(1/12:ℝ) :=
    (by exact_mod_cast hB n : (t n:ℝ)≤(cap n:ℝ)).trans (Nat.floor_le (by positivity))
  refine (mul_le_mul_of_nonneg_right hCap' (by positivity)).trans_eq ?_
  rw [←Real.rpow_add hN]
  norm_num

#print axioms native_0795_slow_supercritical_below_any_diverging_cap
#print axioms native_0795_slow_supercritical_window
end
end JSP960.CriticalQuery.FixedSample

