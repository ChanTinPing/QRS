module

public import CriticalQueryActualLateNativeHoleGramDiagonal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 3500000 in
theorem native_hole_rms_geometry (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    terminalHostDegreeBad n z=false → nativeFIFOSpectralBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      H=residualClosedHole G univ F.state.processed ∧ (n:ℝ)/2≤(H.card:ℝ) ∧
      (FixedRawHostWindow.mean G)/2≤forestActualMeanDegree H G ∧
      R^(397/500:ℝ)≤(F.state.processed.card:ℝ) ∧ (F.state.processed.card:ℝ)≤R^a := by
  let a := (159/200:ℝ)
  have ha : (3/4:ℝ)≤a := by norm_num [a]
  have ha1 : a<4/5 := by norm_num [a]
  let η := nativeCriticalEnergyTolerance a
  have hη : 0<η := by norm_num [η,nativeCriticalEnergyTolerance,a]
  have hPsmall := (native_sqrt_negative_power_tendsto (a-1) (by norm_num [a])).eventually
    (eventually_le_nhds (show (0:ℝ)<1/16 by norm_num))
  have hPL := eventual_const_rpow_absorption (c:=16) (a:=(397/500:ℝ)/2) (b:=a/2) (by norm_num [a])
  filter_upwards [native_tuned_stopped_hole_density a t 1 ha ha1 (by norm_num),
    native_density_tuned_window_eventually t η hη, native_tuned_horizon_eventually a (by norm_num [a] : 0<a),
    native_physical_closed_hole_scale a (by norm_num [a]), hPsmall,hPL,eventually_ge_atTop (4:ℕ)] with
    n hDensity hWindow hT hSize hSmall hPL hn
  intro z
  dsimp only
  intro hG hSpec hEnergy j hr hj w hw hStop
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let r := nativeDensityTunedSize n z t
  let T := nativeDensityTunedHorizon n a
  let q := nativeActualTerminalQ n z
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let d := forestActualMeanDegree H G
  let D := FixedRawHostWindow.mean G
  let K := nativeLateStart T
  have hnN : 0<n := by omega
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hnN
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hn1 : 0<(n:ℝ)-1 := by linarith only [hn4]
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hR1 : 1≤R := by
    have hh : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hM := hWindow z hG
  have hTr : T≤r := by
    have hh := hT.2.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num [a] : a≤1)).trans_eq
      (Real.rpow_one R))
    exact_mod_cast hh.trans hM.1
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have hh := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at hh
    omega
  let x : Fin n := ⟨0,hnN⟩
  obtain ⟨_,hHole,hPlo,hPhi,_⟩ :=
    native_actual_late_stop_is_closed_physical_hole G n r K j hr (hj.trans hTr) x hCap w hw hStop
  change H=residualClosedHole G univ F.state.processed at hHole
  have hP : (F.state.processed.card:ℝ)≤R^a := by
    have hs : (F.state.processed.card:ℝ)≤T := by exact_mod_cast hPhi.trans hj
    exact hs.trans hT.2
  obtain ⟨hH,hC⟩ := hSize z F.state.processed hG hP
  rw [←hHole] at hH hC
  have hT' : (T:ℝ)≤4*(K:ℝ)+3 := by
    exact_mod_cast (show T≤4*K+3 by unfold K nativeLateStart; omega)
  have hPow : 16*R^(397/500:ℝ)≤R^a := by
    unfold R
    rwa [native_sqrt_power_to_population,native_sqrt_power_to_population]
  have hK : R^(397/500:ℝ)≤(K:ℝ) := by
    have hB : 1≤R^(397/500:ℝ) := Real.one_le_rpow hR1 (by norm_num)
    linarith only [hPow,hT',hT.1,hB]
  obtain ⟨_,_,_,hWeak,hErr⟩ := hDensity z hG hSpec hEnergy j hr hj w hw hStop
  change 1-(F.quota:ℝ)*q≤3*R^(a-1) at hWeak
  change |(F.quota:ℝ)*d/(H.card:ℝ)-(F.quota:ℝ)*q|≤1*R^(a-1) at hErr
  change R^(a-1)≤1/16 at hSmall
  have hq : (13/16:ℝ)≤(F.quota:ℝ)*q := calc
    _ = 1-3*(1/16:ℝ) := by norm_num
    _ ≤ 1-3*R^(a-1) := sub_le_sub_left (mul_le_mul_of_nonneg_left hSmall (by norm_num)) _
    _ ≤ _ := sub_le_comm.mp hWeak
  have hk0 : 0<(F.quota:ℝ) := by
    by_cases hk : F.quota=0
    · rw [hk,Nat.cast_zero,zero_mul] at hq
      norm_num at hq
    · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hH0 : 0<(H.card:ℝ) := by linarith only [hH,hn0]
  have hRate : (3/4:ℝ)*q≤d/(H.card:ℝ) := by
    apply le_of_mul_le_mul_left _ hk0
    rw [←mul_div_assoc]
    linarith only [hSmall,hq,(abs_le.mp hErr).1]
  have hCeq : (((univ : Finset (Fin n))\H).card:ℝ)+(H.card:ℝ)=n := by
    have hh := card_sdiff_add_card_eq_card (subset_univ H)
    rw [card_univ,Fintype.card_fin] at hh
    exact_mod_cast hh
  have hCh : (((univ : Finset (Fin n))\H).card:ℝ)≤(n:ℝ)/4 := by
    change (((univ : Finset (Fin n))\H).card:ℝ)≤4*R^(a+1) at hC
    apply hC.trans
    rw [show a+1=(a-1)+2 by ring,Real.rpow_add hR,Real.rpow_two,hR2]
    nlinarith only [mul_le_mul_of_nonneg_right hSmall hn0.le]
  have hHQ : (3/4:ℝ)*((n:ℝ)-1)≤(H.card:ℝ) := by linarith only [hCh,hCeq]
  have hq0 : 0<q := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<13/16).trans_le hq) hk0.le
  have hqD : q*((n:ℝ)-1)=D := by
    change D/((n:ℝ)-1)*((n:ℝ)-1)=D
    field_simp
  have hD2 : D/2≤d := by
    have h1 := (le_div_iff₀ hH0).mp hRate
    have h2 := mul_le_mul_of_nonneg_left hHQ (show 0≤(3/4:ℝ)*q by positivity)
    calc
      D/2 ≤ (3/4:ℝ)*q*((3/4:ℝ)*((n:ℝ)-1)) := by
        rw [show (3/4:ℝ)*q*((3/4:ℝ)*((n:ℝ)-1))=(9/16:ℝ)*(q*((n:ℝ)-1)) by ring, hqD]
        have hdP := mul_pos hq0 hn1
        rw [hqD] at hdP
        linarith only [hdP]
      _ ≤ _ := h2.trans h1
  exact ⟨hHole,hH,hD2,hK.trans (by exact_mod_cast hPlo),hP⟩

#print axioms native_hole_rms_geometry
end
end JSP960.CriticalQuery.FixedSample
