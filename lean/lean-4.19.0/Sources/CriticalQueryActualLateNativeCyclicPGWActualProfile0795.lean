module

public import CriticalQueryActualLateNativeCyclicPGWNativeRates0795
public import CriticalQueryActualLateNativeCyclicPGWProfileClean
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO Reference
open JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM JSP960.TerminalDegreeAdaptive
open JSP960.TerminalDegreeAdaptive.ManySpines
open scoped Classical Topology
noncomputable section

theorem native_terminal_p3_bad_mono {n : ℕ} (z : OriginalRank n) {e₁ e₂ : ℝ}
    (he : e₁≤e₂) (h₁ : terminalHostP3Bad n e₁ z=false) :
    terminalHostP3Bad n e₂ z=false := by
  by_contra hn
  have h₂ := Bool.eq_true_of_not_eq_false hn
  obtain ⟨x,y,hxy,h⟩ := (t4ClassicalBit_iff _).mp h₂
  obtain ⟨hl,hu⟩ := terminal_host_p3_extract n e₁ z h₁ x y hxy
  have hs := native_p3_nominal_nonneg n
  rcases h with h | h
  · have hM := mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) hs
    linarith only [hl,hM,h]
  · have hM := mul_le_mul_of_nonneg_right (add_le_add_right he 1) hs
    linarith only [hu,hM,h]

set_option maxHeartbeats 8200000 in
theorem native_0795_actual_clean_ring_profile_close (t ε : ℝ) (hε : 0<ε) :
    ∃ e>0, e≤1/8 ∧ ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    nativeRMSHostBad n e z=false → terminalHostP3Bad n e z=false →
    nativeCyclicTraceBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card),j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let G₀ := G.comap (Subtype.val : ↥H→Fin n)
      let L := nativeResidualCoreCut0795 n-3
      let K := nativePGWCatalog L
      let μ := (F.quota:ℝ)*nativeActualTerminalQ n z
      let q := forestCoreNativeActivity G₀ K F.quota
      let P := piLaw (fun C=>window (q C) (forest_core_native_activity_nonneg G₀ K F.quota C) 2)
      ∀ (hμ : 0≤μ) (good : ForestCorePacket ↥H→Prop) [DecidablePred good] (hp : 0<eventProb P good),
      EventTVBound (mapLaw (nativeCyclicLawOnGood P good hp)
          (fun w=>nativePhysicalCyclicProfile F.quota L w.val)).mass
        (nativeCyclicCanonicalCountLaw F.quota L μ hμ).mass
        (ε+eventProb P (fun w=>¬good w)) := by
  let γ := min ((ε/2)^2) 1
  let e := min (1/8) (γ/52000)
  have hγ : 0<γ := lt_min (by positivity) (by norm_num)
  have hγ₁ : γ≤1 := min_le_right _ _
  have hγ₂ : γ≤(ε/2)^2 := min_le_left _ _
  have he : 0<e := lt_min (by norm_num) (by positivity)
  have heU : e≤1/8 := min_le_left _ _
  have heγ : 26000*e≤γ/2 := by
    have h := min_le_right (1/8:ℝ) (γ/52000)
    linarith only [h]
  refine ⟨e,he,heU,?_⟩
  have hS : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 := (native_sqrt_negative_power_tendsto (-41/200) (by norm_num)).eventually
    (eventually_le_nhds (show 0<γ/(4*98304) by positivity))
  have h2 := (native_sqrt_negative_power_tendsto (-29/50) (by norm_num)).eventually
    (eventually_le_nhds (show 0<γ/(4*5000000000000) by positivity))
  have h3 := (native_sqrt_negative_power_tendsto (-2) (by norm_num)).eventually
    (eventually_le_nhds (show 0<ε/384 by positivity))
  filter_upwards [native_0795_actual_cyclic_rate_l1 t e he heU,
    native_0795_stopped_cyclic_production_bounds t e he,
    native_tuned_stopped_hole_density (159/200) t e (by norm_num) (by norm_num) he,
    hS.eventually (eventually_ge_atTop (4:ℝ)),h1,h2,h3] with n hRate hDoor hDensity hR h1 h2 h3
  intro z R a G r T hG hP3 hTrace hU j hr hj w hw hStop F H G₀ L K μ q P hμ good _ hp
  have hRate' := hRate z hG hP3 hTrace hU j hr hj w hw hStop
  have hP3n := native_terminal_p3_bad_mono z (show e≤1 by linarith only [heU]) hP3
  obtain ⟨hH,_,hrLo,hrHi,_,_⟩ := hDoor z hG hP3n hU j hr hj w hw hStop
  obtain ⟨hDeg,hSpec,_⟩ := native_fifo_host_gate_extract z (Bool.or_eq_false_iff.mp hG).1
  obtain ⟨_,_,hSub,_,_⟩ := hDensity z hDeg hSpec hU j hr hj w hw hStop
  have hR' : 4≤R := hR
  have hR0 : 0<R := by linarith only [hR']
  have hR1 : 1≤R := by linarith only [hR']
  let p := (F.quota:ℝ)/Fintype.card ↥H
  have hH' : R^2/2≤(Fintype.card ↥H:ℝ) := by simpa only [Fintype.card_coe] using hH
  have hH0 : 0<(Fintype.card ↥H:ℝ) := (by positivity : 0<R^2/2).trans_le hH'
  have hP : p≤4/R := by
    refine (div_le_div_of_nonneg_right hrHi hH0.le).trans ((div_le_div_of_nonneg_left
      (show 0≤2*R by positivity) (by positivity) hH').trans_eq ?_)
    field_simp
    ring
  have hP₁ : p≤1 := hP.trans ((div_le_iff₀ hR0).mpr (by linarith only [hR']))
  have hk : 2≤F.quota := Nat.cast_le.mp (show (2:ℝ)≤F.quota by linarith only [hR',hrLo])
  have hμU : μ≤1 := by
    have h : 0≤R^(a-1)/64 := by positivity
    have hs : R^(a-1)/64≤1-μ := hSub
    linarith only [hs,h]
  have hE := hRate'.trans (show 26000*e+98304*R^(-41/200:ℝ)+5000000000000*R^(-29/50:ℝ)≤γ by
    have h₁ : R^(-41/200:ℝ)≤γ/(4*98304) := h1
    have h₂ : R^(-29/50:ℝ)≤γ/(4*5000000000000) := h2
    linarith only [h₁,h₂,heγ])
  have ht := native_cyclic_clean_physical_profile_close G₀ F.quota L hk μ hμ hμU γ hγ.le hP₁ good hE hp
  have hL : (L:ℝ)≤2*R := by
    have hLT : L≤⌈R^(21/100:ℝ)⌉₊ := Nat.sub_le _ _
    have hCeil := (Nat.ceil_lt_add_one (by positivity : 0≤R^(21/100:ℝ))).le
    have hrPow := Real.rpow_le_rpow_of_exponent_le hR1 (show (21/100:ℝ)≤1 by norm_num)
    rw [Real.rpow_one] at hrPow
    linarith only [show (L:ℝ)≤(⌈R^(21/100:ℝ)⌉₊:ℕ) from Nat.cast_le.mpr hLT,hCeil,hrPow,hR1]
  have hSpend : p^3*((L:ℝ)+γ)≤ε/2 := by
    have h' : (L:ℝ)+γ≤3*R := by linarith only [hL,hγ₁,hR1]
    have hh := mul_le_mul (pow_le_pow_left₀ (by unfold p; positivity) hP 3) h'
      (by positivity : 0≤(L:ℝ)+γ) (by positivity : 0≤(4/R)^3)
    refine hh.trans ?_
    have hEq : (4/R)^3*(3*R)=192*R^(-2:ℝ) := by
      rw [Real.rpow_neg hR0.le,Real.rpow_two]
      field_simp
      ring
    rw [hEq]
    have h₃ : R^(-2:ℝ)≤ε/384 := h3
    linarith only [h₃]
  have hHalf : √γ≤ε/2 := (Real.sqrt_le_sqrt hγ₂).trans_eq (Real.sqrt_sq (by positivity))
  intro E
  exact (ht E).trans (by linarith only [hSpend,hHalf])

#print axioms native_0795_actual_clean_ring_profile_close
end
end JSP960.CriticalQuery.FixedSample
