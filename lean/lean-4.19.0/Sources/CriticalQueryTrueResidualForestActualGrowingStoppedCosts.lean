module

public import CriticalQueryTrueResidualForestActualGrowingStoppedDegree
public import CriticalQueryTrueResidualForestActualGrowingStoppedComponents
public import CriticalQueryTrueResidualForestActualOriginalBadSource
public import CriticalQueryTrueResidualForestActualOriginalStoppedCost
public import CriticalQueryTrueResidualForestActualStoppedAveraging
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable FIFO Poissonization
open scoped Classical
noncomputable section

/-- All actual per-stop physical forest bills before cyclic conditioning.
Tapes are weighted by their literal native law; the same original sample
pays the omissions and density terms. -/
theorem native_stopped_forest_physical_costs_raw_roster (pow β ε : ℝ)
    (hpow : 0<pow) (hβ : 0<β) (hε : 0<ε)
    (hβGate : ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      terminalHostDegreeBad n z=false →
      ∀ x, |degreeReal (terminalSampleHost n z) x-FixedRawHostWindow.mean (terminalSampleHost n z)|
        ≤(√(n:ℝ))^(1-β)) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : OriginalRank n) (r : ℕ),
      let R := √(n:ℝ)
      let a := (159/200:ℝ)
      let G := terminalSampleHost n z
      let M := FixedRawHostWindow.mean G

      let T := nativeDensityTunedHorizon n a
      let J := nativeLateStart T
      let K := 3*nativeLateForestComponentCap n
      let U := (univ : Finset (Fin n))
      let d := ⌈(n:ℝ)^pow⌉₊
      let m := nativeLateForestComponentCap n
      (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
      nativeRMSHostBad n 1 z=false →
      nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
      ∃ hr : r≤U.card, ∃ Δ B : ℕ, ∃ E : ℝ, (Δ:ℝ)≤2*R ∧ (B:ℝ)≤R^(1/200:ℝ) ∧
      (K:ℝ)≤R^(21/50:ℝ) ∧ (∀ x,(U.filter (G.Adj x)).card≤Δ) ∧
      (∀ x y,y≠x → (U.filter (fun v=>G.Adj x v∧G.Adj y v)).card≤B) ∧
      R/2≤M ∧ M≤3*R/4 ∧ 0≤E ∧
      let init := initCanonical U r hr
      let Q := fun S=>forestOriginalSliceDensityError G U S Δ K (M/(n:ℝ)) E ((n:ℝ)/8)+1/(n:ℝ)
      let badSource := fun S=>forestOriginalBadSource G U S R M E (R^(1-β)) K
      let phys (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
        orderedForwardCursor G n j init w
      let P (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
        retainedSliceLaw (phys j w).state.unseen (phys j w).quota (phys j w).valid
      nativeStoppedWeightedCost G init n J T
        (fun j w=>pathMean (P j w) (fun S=>R*(Q ((phys j w).state.processed∪S))^2))≤ε ∧
      nativeStoppedWeightedCost G init n J T
        (fun j w=>pathMean (P j w) (fun S=>R*(if badSource ((phys j w).state.processed∪S) then 1 else 0)))≤ε ∧
      nativeStoppedWeightedCost G init n J T
        (fun j w=>pathMean (P j w) (fun S=>R*(if ∃ v∈S,d≤(hostHits G v S).card then 1 else 0)))≤ε ∧
      nativeStoppedWeightedCost G init n J T
        (fun j w=>pathMean (P j w) (fun S=>R*(if ∃ v∈S,m≤(rootedSampleComponent G S v).card then 1 else 0)))≤ε ∧
      nativeStoppedWeightedCost G init n J T
        (fun j w=>pathMean (P j w) (fun S=>∑ v∈S,((rootedSampleComponent G S v).card:ℝ)^2))≤70000000000*R^(323/200:ℝ) := by
  let a := (159/200:ℝ)
  have hD := native_actual_original_weighted_density_energy_at_late_stop (ε/4) (by positivity)
  have hB := native_forest_bad_original_source_tail β (ε/2) hβ (by positivity)
  have hW := native_actual_stopped_forest_degree_tail_raw_roster pow 2 hpow
  have hC := native_actual_stopped_component_bounds_raw_roster 3

  have hT := native_tuned_horizon_eventually a (by unfold a; norm_num)
  have hComp := native_late_forest_component_scalars
  have hM := terminal_host_degree_radius_small (1/32) (by norm_num)
  have hP := native_sqrt_negative_power_tendsto (-2) (by norm_num)
  have hP' := hP.eventually (eventually_le_nhds (show 0<ε/4 by positivity))
  filter_upwards [hD,hB,hW,hC,hT,hM,hComp,hβGate,hP',eventually_ge_atTop (16:ℕ)]
    with n hD hB hW hC hT hM hComp hβGate hP' hn
  intro z r
  dsimp only
  intro hRaw hz hU
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let M := FixedRawHostWindow.mean G

  let T := nativeDensityTunedHorizon n a
  let J := nativeLateStart T
  let m := nativeLateForestComponentCap n
  let K := 3*m
  let U := (univ : Finset (Fin n))
  let d := ⌈(n:ℝ)^pow⌉₊
  have hn0 : 0<n := by omega
  have hnP : 0<(n:ℝ) := Nat.cast_pos.mpr hn0
  have hR0 : 0<R := Real.sqrt_pos.mpr hnP
  have hR2 : R^2=n := Real.sq_sqrt hnP.le
  have hR4 : 4≤R := by
    have h := Real.sqrt_le_sqrt (show (16:ℝ)≤n by exact_mod_cast hn)
    simpa only [R,show √(16:ℝ)=4 by rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]] using h
  have hR1 : 1≤R := by linarith only [hR4]
  have hGate := (Bool.or_eq_false_iff.mp hz).1
  obtain ⟨hGD,hGS,_⟩ := native_fifo_host_gate_extract z hGate
  have hRL := hRaw.1
  have hRU := hRaw.2.1
  change R≤(r:ℝ) at hRL
  change (r:ℝ)≤2*R at hRU
  have hrN' : r<U.card := by
    have h : (r:ℝ)<(n:ℝ) := by
      rw [←hR2]
      nlinarith only [hRU,hR4,mul_le_mul_of_nonneg_right hR4 hR0.le]
    unfold U
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast h
  have hTR : T≤r := by
    have hh := hT.2.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num [a] : a≤1)).trans_eq
      (Real.rpow_one R))
    exact_mod_cast hh.trans hRL
  have hm : 0<m := Nat.ceil_pos.mpr (by positivity)
  have hK₁ : 1≤K := by unfold K; omega
  have hKK : (K:ℝ)≤R^(21/50:ℝ) := by
    unfold K m nativeLateForestComponentCap
    -- The integer rounding is paid in the same proved scalar window.
    exact hComp.2.2.1
  have hUE : nativeActualTerminalEnergy n z≤R^(301/100:ℝ) := hU.trans
    (Real.rpow_le_rpow_of_exponent_le hR1 (by unfold nativeCriticalEnergyTolerance; have h := min_le_left (1/1000:ℝ) ((4-5*a)/128); linarith only [h]))
  obtain ⟨Δ,B,E,b₀,hE,hEU,hb₀,hb₀R,hΔ,hB',hDeg,hCode,hRows,hDensity⟩ :=
    hD z hGate hUE r J T K hrN' hRU hTR hK₁ hKK
  have hM' := native_tuned_mean_slack n z hn0 hGD hM
  have hMlo : (2/3:ℝ)*R≤M := hM'.1
  have hMhi : M≤(3/4)*R := hM'.2
  have hML : R/2≤M := by linarith only [hMlo,hR0]
  have hMU : M≤3*R/4 := by linarith only [hMhi]
  have hHC (x : Fin n) : (hostHits G x U).card≤n+2 := by
    have h := card_le_card (subset_univ (hostHits G x U))
    rw [card_univ,Fintype.card_fin] at h
    omega
  let Q := fun S=>forestOriginalSliceDensityError G U S Δ K (M/(n:ℝ)) E ((n:ℝ)/8)
  let B₀ := fun S=>forestOriginalBadSource G U S R M E (R^(1-β)) K
  let init := initCanonical U r hrN'.le
  have hBnd := hB z (hβGate z hGD) hML hMU hUE r Δ B K E b₀ hRU hΔ hB' hKK hDeg
    (fun x y h=>hCode x y h.symm) hRows
  have hBC := native_stop_original_uniform_guard_once G r n J T hrN'.le hTR ⟨0,hn0⟩ hHC
    (fun _ _=>True) (fun S=>R*(if B₀ S then 1 else 0)) (by intro S; dsimp only; split <;> positivity)
  rw [sliceMean_smul] at hBC
  have hBC' : originalStoppedCost G r n J T hrN'.le (fun _ _=>True)
      (fun S=>R*(if B₀ S then 1 else 0))≤ε :=
    hBC.trans (hBnd.trans (by linarith only [hb₀R,hε]))
  have hQ0 := hDensity (fun _ _=>True)
  have hQ := original_stopped_cost_loopless G r n J T hrN'.le hTR ⟨0,hn0⟩ hHC (fun _ _=>True)
    R (1/(n:ℝ)) hR0.le Q (ε/4) hQ0
  have hTail1 : R^(-2:ℝ)≤ε/4 := hP'
  have hSc : 2*R*(1/(n:ℝ))^2≤ε/2 := by
    have hInv : R^(-2:ℝ)=1/R^2 := by rw [Real.rpow_neg (by positivity),Real.rpow_two,one_div]
    rw [hInv] at hTail1
    have hRt : 2*R*(1/(n:ℝ))^2≤2*(1/R^2) := by
      rw [←hR2]
      have he : 2*R*(1/R^2)^2=2*R^(-3:ℝ) := by
        rw [Real.rpow_neg hR0.le,show R^(3:ℝ)=R^3 by norm_cast]
        field_simp; ring
      rw [he,←hInv]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num))
        (by norm_num)
    exact hRt.trans (by linarith only [hTail1])
  let phys (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    orderedForwardCursor G n j init w
  let P (j : ℕ) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j) :=
    retainedSliceLaw (phys j w).state.unseen (phys j w).quota (phys j w).valid
  let FW := fun S=>if ∃ v∈S,d≤(hostHits G v S).card then (1:ℝ) else 0
  let FC := fun S=>if ∃ v∈S,m≤(rootedSampleComponent G S v).card then (1:ℝ) else 0
  let FM := fun S=>∑ v∈S,((rootedSampleComponent G S v).card:ℝ)^2
  have hWCost : nativeStoppedWeightedCost G init n J T
      (fun j w=>pathMean (P j w) (fun S=>R*FW S))≤ε := by
    refine (native_stopped_weighted_cost_mono_on_pos G init n J T _ (fun _ _=>ε) ?_).trans
      (native_stopped_weighted_cost_constant G init n J T ε hε.le)
    intro j hj w hw hs
    rw [pathMean_sliceLaw,sliceMean_smul]
    have h := hW z r hRaw hz hU j hrN'.le hj w hw hs
    have hh := mul_le_mul_of_nonneg_left h hR0.le
    refine hh.trans ?_
    rw [show (n:ℝ)^(-2:ℝ)=R^(-4:ℝ) by unfold R; rw [native_sqrt_power_to_population]; congr 1; norm_num]
    calc
      _ = R^(-3:ℝ) := by rw [show R*R^(-4:ℝ)=R^(1:ℝ)*R^(-4:ℝ) by rw [Real.rpow_one],←Real.rpow_add hR0]; congr 1; norm_num
      _ ≤ R^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      _ ≤ ε := hTail1.trans (by linarith only [hε])
  have hCloc (j : ℕ) (hj : j≤T) (w : Path (IntegerAction n×OrderedArrival n (Fin n)) j)
    (hw : 0<(orderedTrueTape G n j init).mass w) (hs : firstLateEmpty J j (mapPath Prod.fst j w)=some j) :=
    hC z r hRaw hz hU j hrN'.le hj w hw hs
  have hCCost : nativeStoppedWeightedCost G init n J T
      (fun j w=>pathMean (P j w) (fun S=>R*FC S))≤ε := by
    refine (native_stopped_weighted_cost_mono_on_pos G init n J T _ (fun _ _=>ε) ?_).trans
      (native_stopped_weighted_cost_constant G init n J T ε hε.le)
    intro j hj w hw hs
    rw [pathMean_sliceLaw,sliceMean_smul]
    have hh := mul_le_mul_of_nonneg_left (hCloc j hj w hw hs).2.1 hR0.le
    refine hh.trans ?_
    have he : R*R^(-3:ℝ)=R^(-2:ℝ) := by rw [show R*R^(-3:ℝ)=R^(1:ℝ)*R^(-3:ℝ) by rw [Real.rpow_one],←Real.rpow_add hR0]; congr 1; norm_num
    rw [he]
    exact hTail1.trans (by linarith only [hε])
  have hMCost : nativeStoppedWeightedCost G init n J T
      (fun j w=>pathMean (P j w) FM)≤70000000000*R^(323/200:ℝ) := by
    refine (native_stopped_weighted_cost_mono_on_pos G init n J T _ (fun _ _=>70000000000*R^(323/200:ℝ)) ?_).trans
      (native_stopped_weighted_cost_constant G init n J T _ (by positivity))
    intro j hj w hw hs
    rw [pathMean_sliceLaw]
    exact (hCloc j hj w hw hs).2.2
  refine ⟨hrN'.le,Δ,B,E,hΔ,hB',hKK,hDeg,(fun x y h=>hCode x y h.symm),hML,hMU,hE,?_,?_,hWCost,hCCost,hMCost⟩
  · have hh := hQ.trans (by linarith only [hSc,hε] : 2*(ε/4)+2*R*(1/(n:ℝ))^2≤ε)
    simpa only [originalStoppedCost,nativeStoppedWeightedCost,and_true] using hh
  · simpa only [originalStoppedCost,nativeStoppedWeightedCost,and_true] using hBC'

#print axioms native_stopped_forest_physical_costs_raw_roster
end
end JSP960.CriticalQuery.FixedSample


