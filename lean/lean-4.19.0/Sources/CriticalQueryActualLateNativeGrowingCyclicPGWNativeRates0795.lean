module

public import CriticalQueryActualLateNativeCyclicOnlyDebt0795
public import CriticalQueryActualLateNativeCyclicPGWMeanNominal
public import CriticalQueryActualLateNativeCyclicPGWLongPhysicalRates
public import CriticalQueryActualLateNativeCyclicPGWShortPhysicalRates
public import CriticalQueryActualLateNativeCyclicPGWTraceHole
public import CriticalQueryActualLateNativeCyclicPGWIntensitySplit
public import CriticalQueryActualLateNativeGrowingCyclicPhysicalPerronGate
public import CriticalQueryActualLateNativeCyclicHoleReadout
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO Reference
open JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM JSP960.TerminalDegreeAdaptive
open JSP960.TerminalDegreeAdaptive.ManySpines
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 13500000 in
theorem native_0795_actual_cyclic_rate_l1_raw_roster
    (e : ℝ) (he : 0<e) (heU : e≤1/8) :
    ∀ᶠ n : ℕ in atTop,∀ (z : OriginalRank n) (r : ℕ),
      let R := √(n:ℝ)
      let a := (159/200:ℝ)
      let G := terminalSampleHost n z

      let T := nativeDensityTunedHorizon n a
      (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
      nativeRMSHostBad n e z=false → terminalHostP3Bad n e z=false →
      nativeCyclicTraceBad n z=false →
      nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
      ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
      ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
        0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
        firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
        let F := orderedForwardCursor G n j (initCanonical univ r hr) w
        let H := F.state.unseen
        let G₀ := G.comap (Subtype.val : ↥H→Fin n)
        let L := nativeResidualCoreCut0795 n-3
        let q := (F.quota:ℝ)/Fintype.card ↥H
        let μ := (F.quota:ℝ)*nativeActualTerminalQ n z
        (∑ l : Fin L,|q^(l.val+4)*(forestCoreCatalogLength G₀ (l.val+4)).card-nativeCyclicLengthIntensity μ l|)≤
          26000*e+98304*R^(-41/200:ℝ)+5000000000000*R^(-29/50:ℝ) := by
  let a : ℝ := 159/200
  have ha : a<1 := by norm_num [a]
  have hs : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hE₁ := (native_sqrt_negative_power_tendsto (-41/200) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<1 by norm_num))
  have hE₂ := (native_sqrt_negative_power_tendsto (-41/100) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<1/8 by norm_num))
  have hE₃ := ((tendsto_rpow_neg_atTop nativeFIFOSpectralEta_pos).comp
     (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_le_nhds (show 0<e^2 by positivity))
  have hE₄ := hs.eventually (eventually_ge_atTop (2/e))
  filter_upwards [native_0795_stopped_cyclic_production_bounds_raw_roster e he,native_stopped_mode_0795_raw_roster_gate e he,
    native_stopped_hole_density_raw_roster a e (by norm_num [a]) (by norm_num [a]) he,
    native_cyclic_closed_mean_nominal a e ha he (by linarith),native_physical_closed_hole_scale a ha,
    native_tuned_horizon_eventually a (by norm_num [a]),
    terminal_host_degree_radius_small e he,native_terminal_spectral_scale_small (1/256) (by norm_num),
    hs.eventually (native_eventual_power_domination 2 (1/2000) (1/200) (by norm_num)),
    hE₁,hE₂,hE₃,hE₄,eventually_ge_atTop (1:ℕ)] with n hProd hMode hDen hMean hSize hTime 
    hRad hScale hBbig hE₁ hE₂ hE₃ hE₄ hn
  intro z r R a' G T hRaw hGate hP3 hTrace hU j hr hj w hw hStop F H G₀ L q μ
  let : DecidableRel G₀.Adj := fun x y=>inferInstanceAs (Decidable (G.Adj x.val y.val))
  let D := nativeDegreeScale n
  let B := nativeFIFOCap n (1/4000)
  let A := forestAdjMatrix G
  let σ := (n:ℝ)^(-nativeFIFOSpectralEta)
  let δ := R^(-41/200:ℝ)
  have hN : 0<n := by omega
  have hN0 : 0<(n:ℝ) := by exact_mod_cast hN
  have hR0 : 0<R := Real.sqrt_pos.mpr hN0
  have hR1 : 1≤R := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast hn)
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hN0.le
  have hδEq : R^(a-1)=δ := by unfold a δ; norm_num
  have hD0 : 0<D := Real.sqrt_pos.mpr (by positivity)
  have hDsq : D^2=(n:ℝ)/2 := Real.sq_sqrt (by positivity)
  have hDL : R/2≤D := by
    apply (sq_le_sq₀ (by positivity) hD0.le).mp
    rw [div_pow,hR2,hDsq]
    linarith only [hN0]
  have hDU : D≤R := by
    apply (sq_le_sq₀ hD0.le hR0.le).mp
    rw [hDsq,hR2]
    linarith only [hN0]
  obtain ⟨hDegree,hSpec,hCode⟩ := native_fifo_host_gate_extract z (Bool.or_eq_false_iff.mp hGate).1
  have hP3c : terminalHostP3Bad n 1 z=false := by
    by_contra hh
    have hTrue : terminalHostP3Bad n 1 z=true := Bool.eq_true_of_not_eq_false hh
    obtain ⟨x,y,hxy,h⟩ := (t4ClassicalBit_iff _).mp hTrue
    obtain ⟨l,u⟩ := terminal_host_p3_extract n e z hP3 x y hxy
    have hScale := native_p3_nominal_nonneg n
    have h0 := mul_nonneg (show 0≤1-e by linarith only [heU]) hScale
    have h1 := mul_le_mul_of_nonneg_right (show 1+e≤1+1 by linarith only [heU]) hScale
    rcases h with h | h
    · linarith only [h,l,h0]
    · linarith only [h,u,h1]
  obtain ⟨hHlo,hHhi,_,hRU,hGD,_⟩ := hProd z r hRaw hGate hP3c hU j hr hj w hw hStop
  obtain ⟨hHole,_,hMuLo,_,_⟩ := hDen z r hRaw hDegree hSpec hU j hr hj w hw hStop
  obtain ⟨v,lam,ψ,hv,hvU,hM,hCal,hνg,_⟩ := hMode z r hRaw hGate hU j hr hj w hw hStop
  have hH0 : 0<(H.card:ℝ) := (by positivity : 0<R^2/2).trans_le hHlo
  let : Nonempty ↥H := ⟨⟨(card_pos.mp (Nat.cast_pos.mp hH0)).choose,
    (card_pos.mp (Nat.cast_pos.mp hH0)).choose_spec⟩⟩
  let d := forestActualMeanDegree H G
  have hD' (x : Fin n) : D*(1-e)≤degreeReal G x∧degreeReal G x≤D*(1+e) := by
    have h : |degreeReal G x-D|≤terminalHostDegreeRadius n*D := by
      apply le_of_not_gt
      intro hh
      have hBit : terminalHostDegreeBad n z=true := (t4ClassicalBit_iff _).mpr ⟨x,hh⟩
      simp [hDegree] at hBit
    obtain ⟨h1,h2⟩ := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hRad hD0.le))
    exact ⟨by linarith only [h1],by linarith only [h2]⟩
  have hPbound (x y : Fin n) (hxy : x≠y) :
      (1-e)*(D^3/Fintype.card (Fin n))≤residualSimpleThreePaths G x y ∧
        residualSimpleThreePaths G x y≤(1+e)*(D^3/Fintype.card (Fin n)) := by
    obtain ⟨h1,h2⟩ := terminal_host_p3_extract n e z hP3 x y hxy
    simpa only [nativeP3Nominal,Fintype.card_fin] using And.intro h1.le h2.le
  have hPmax (x y : Fin n) : residualSimpleThreePaths G x y≤2*R := by
    by_cases h : x=y
    · subst y; simp [residualSimpleThreePaths,hR0.le]
    · have hh := (terminal_host_p3_extract n 1 z hP3c x y h).2.le
      have hD' : nativeP3Nominal n≤R := by
        unfold nativeP3Nominal
        apply (div_le_iff₀ hN0).mpr
        exact (pow_le_pow_left₀ hD0.le hDU 3).trans_eq (by rw [pow_succ _ 2,hR2,mul_comm])
      linarith only [hh,mul_le_mul_of_nonneg_left hD' (show 0≤(2:ℝ) by norm_num)]
  have hDe : 1≤e*D := by
    have h' := mul_le_mul_of_nonneg_left (show 2/e≤R from hE₄) he.le
    have h0 : e*(2/e)=2 := by field_simp
    rw [h0] at h'
    nlinarith only [h',mul_le_mul_of_nonneg_left hDL he.le]
  have hdG := native_short_full_ring_calibration G (physical_terminal_sampleHost_isTriangleFree n z)
    D e hD0 he.le (by linarith) hDe (by simpa using hN0) hD' hPbound
  have hT1 : (T:ℝ)≤R^a := hTime.2
  have hTr : T≤r := by
    have h := hRaw.1
    exact Nat.cast_le.mp (hT1.trans ((Real.rpow_le_rpow_of_exponent_le hR1 ha.le).trans_eq (Real.rpow_one _)) |>.trans h)
  have hPop (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have h := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    simp only [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨_,_,_,hProc,_⟩ := native_actual_late_stop_is_closed_physical_hole G n r
    (nativeLateStart T) j hr (hj.trans hTr) ⟨0,hN⟩ hPop w hw hStop
  have hPc : (F.state.processed.card:ℝ)≤R^a :=
    (Nat.cast_le.mpr (hProc.trans hj)).trans hT1
  have hCoarse := native_fifo_host_gate_exponent_mono hn z
    (show (1/4000:ℝ)≤(1-a)/4 by norm_num [a]) (Bool.or_eq_false_iff.mp hGate).1
  have hNear : (1-e)*D≤d ∧ d≤(1+e)*D := by
    have heq : H=residualClosedHole G univ F.state.processed := hHole
    unfold d
    rw [heq]
    exact hMean z F.state.processed hCoarse hPc
  have hCsize : ((univ\H).card:ℝ)≤4*R^(a+1) := by
    have heq : H=residualClosedHole G univ F.state.processed := hHole
    rw [heq]
    exact (hSize z F.state.processed hDegree hPc).2
  have hLamNear : (1-e)*D≤lam ∧ lam≤(1+2*e)*D := by
    have hw : v≤e/8 := by
      have hh : R^(2*(a-1))≤1/8 := by
        rw [show 2*(a-1)=(-41/100:ℝ) by norm_num [a]]
        exact hE₂
      have h := mul_le_mul_of_nonneg_left hh he.le
      linarith only [hvU,h]
    refine ⟨hNear.1.trans hM.1,?_⟩
    have hV : (1+e)*(1+e/4)≤1+2*e := by
      nlinarith only [he,mul_le_mul_of_nonneg_right heU he.le]
    exact hM.2.1.trans ((mul_le_mul hNear.2 (show 1+2*v≤1+e/4 by linarith)
      (by positivity) (by positivity)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hV hD0.le]))
  have hLam : R/8≤lam := by
    have h := mul_le_mul (show 1/4≤1-e by linarith only [heU]) hDL (by positivity : 0≤R/2) (by linarith only [heU] : 0≤1-e)
    linarith only [h,hLamNear.1]
  have hLam0 : 0<lam := (by positivity : 0<R/8).trans_le hLam
  have hφ : ∀ x,0<ψ x := fun x=>by linarith only [(hM.2.2.1 x).1]
  have hδ1 : δ≤1 := hE₁
  have hq : 0≤q := by unfold q; positivity
  have hq' : q=(F.quota:ℝ)/H.card := by unfold q; rw [Fintype.card_coe]
  have hqU : q≤4/R := by
    rw [hq']
    refine (div_le_div_of_nonneg_right hRU hH0.le).trans ((div_le_div_of_nonneg_left
      (show 0≤2*R by positivity) (by positivity) hHlo).trans_eq ?_)
    field_simp
    nlinarith only [hR2]
  have hμ : 0≤μ := by
    unfold μ nativeActualTerminalQ
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (forest_actual_mean_degree_nonneg _ _) (by
      have h : (1:ℝ)≤n := by exact_mod_cast hn
      linarith only [h]))
  have hμg : δ/128≤1-μ := by
    change R^(a-1)/64≤1-μ at hMuLo
    rw [hδEq] at hMuLo
    linarith only [hMuLo,show 0≤δ by positivity]
  have hν : δ/128≤1-q*lam := by
    have heq : q*lam=(F.quota:ℝ)*lam/(H.card:ℝ) := by rw [hq']; ring
    rw [heq]
    rw [←hδEq]
    exact hνg
  have hCal' : |q*lam-μ|≤e*δ := by
    rw [show q*lam=(F.quota:ℝ)*lam/(H.card:ℝ) by rw [hq']; ring,←hδEq]
    exact hCal
  have hμU : μ≤1 := by linarith only [hμg,show 0≤δ/128 by positivity]
  have hShortCal : |q*D-μ|≤9*e := by
    have hL : |D-lam|≤2*e*D := by
      rw [abs_le]
      constructor <;> nlinarith only [hLamNear.1,hLamNear.2,mul_nonneg he.le hD0.le]
    have hA : |q*D-q*lam|≤8*e := by
      rw [←mul_sub,abs_mul,abs_of_nonneg hq]
      refine (mul_le_mul hqU hL (abs_nonneg _) (by positivity : 0≤4/R)).trans ?_
      have h := mul_le_mul_of_nonneg_left hDU (by positivity : 0≤(4/R)*(2*e))
      have hEq : (4/R)*(2*e)*R=8*e := by field_simp;ring
      rw [hEq] at h
      simpa only [mul_assoc] using h
    exact (abs_sub_le _ (q*lam) _).trans ((add_le_add hA hCal').trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hδ1 he.le]))
  have hRet (x y : H) (l : ℕ) (hl : 3≤l) :
      forestKernelIterate univ (forestPerronTransition (fun (x y : H)=>A x y) lam ψ)
        (forestPointAtom y) l x≤12288/R^2 := by
    let P := forestPerronTransition (fun (x y : H)=>A x y) lam ψ
    have hA (x y : Fin n) : 0≤A x y := by unfold A forestAdjMatrix; split <;> norm_num
    have hRaw := (native_terminal_cyclic_degree_and_atom_three hN z hDegree (by linarith only [hRad,heU]) hP3c).2
    obtain ⟨hP,hRow,_⟩ := forest_perron_transition_good (fun (x y : H)=>A x y) lam ψ
      (fun x y=>hA x y) (fun x y=>forest_adj_matrix_symm G x y) hLam0 hφ hM.2.2.2.1
    have hRet' (l : ℕ) (x : H) : forestKernelIterate univ P (forestPointAtom y) (l+3) x≤4*(6*R)/lam^3 := by
      induction l generalizing x with
      | zero => exact forest_hole_perron_three_cap H A hA lam hLam0 ψ hM.2.2.1 (6*R) (by positivity) hRaw x y
      | succ l ih =>
        change (∑ u,P x u*forestKernelIterate univ P (forestPointAtom y) (l+3) u)≤_
        exact (sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (ih u) (hP _ _))).trans_eq
          (by rw [←sum_mul,hRow,one_mul])
    have hB' := hRet' (l-3) x
    rw [Nat.sub_add_cancel hl] at hB'
    refine hB'.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity : 0≤R/8) hLam 3)).trans_eq ?_)
    field_simp
    ring
  have hTrace' : forestWalkTrace univ
      (forestPerronTransition (fun (x y : H)=>A x y) lam ψ) 6-1≤136*e := by
    have hE : σ≤e^2 := hE₃
    have hG := native_cyclic_trace_gate_extract z hTrace
    rw [native_degree_nominal_exact hN] at hG
    have hT := native_cyclic_trace_hole_budget G H D σ e lam ψ hD0 (by positivity)
      he.le (by linarith) (by nlinarith only [hE,sq_nonneg e]) (by nlinarith only [hLamNear.1]) hφ hG
    exact hT.trans (by nlinarith only [hE,mul_le_mul_of_nonneg_right (show e≤1 by linarith only [heU]) he.le])
  have hSG : 34*(2*√(nativeFIFOSpectralScale n)/lam)^2≤1/4 := by
    have h0 : 0≤2*√(nativeFIFOSpectralScale n)/lam := by positivity
    have hUB : 2*√(nativeFIFOSpectralScale n)/lam≤1/16 := by
      apply (div_le_iff₀ hLam0).mpr
      linarith only [show √(nativeFIFOSpectralScale n)≤(1/256:ℝ)*R from hScale,hLam]
    have h := pow_le_pow_left₀ h0 hUB 2
    norm_num at h
    linarith only [h]
  have hB0 : (B:ℝ)≤R^(1/200:ℝ) := by
    have hE : (n:ℝ)^(1/4000:ℝ)=R^(1/2000:ℝ) := by
      unfold R
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hN0.le]
      norm_num
    have hU : (B:ℝ)≤(n:ℝ)^(1/4000:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hs : 1≤R^(1/2000:ℝ) := Real.one_le_rpow hR1 (by norm_num)
    linarith only [hE,hU,hs,show 2*R^(1/2000:ℝ)≤R^(1/200:ℝ) from hBbig]
  have hUD (x : H) : degreeReal G₀ x≤2*R :=
    (Nat.cast_le.mpr ((native_cyclic_induced_degrees_codegrees_mono G H).1 x)).trans (hGD x.val)
  have hUC (x y : H) (hxy : x≠y) : residualRawTwoWalks G₀ x y≤(B:ℝ) := by
    have h := hCode x.val y.val
    rw [codegreeOff,ite_eq_right (fun heq=>hxy (Subtype.ext heq))] at h
    exact (Nat.cast_le.mpr ((native_cyclic_induced_degrees_codegrees_mono G H).2 x y)).trans h
  have hJbig : ((univ\H).card:ℝ)/R^2≤4*δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    have heq : 4*R^(a+1)=4*δ*R^2 := by
      rw [←hδEq,mul_assoc,←Real.rpow_natCast,←Real.rpow_add hR0]
      congr 2
      push_cast
      ring
    exact hCsize.trans_eq heq
  have hShort (k : ℕ) (hk : k∈({4,5}:Finset ℕ)) :
      |q^k*(forestCoreCatalogLength G₀ k).card-μ^k/(2*(k:ℝ))|≤12800*e+49152*δ := by
    have h := native_pgw_short_physical_budget G (physical_terminal_sampleHost_isTriangleFree n z) H R q D μ e
      hR1 hq hqU hD0.le hDU hμ hμU he.le hdG hGD hPmax k hk
    have ht : 12288*((univ\H).card:ℝ)/R^2≤49152*δ := by
      have hh := mul_le_mul_of_nonneg_left hJbig (show (0:ℝ)≤12288 by norm_num)
      convert hh using 1 <;> ring
    linarith only [h,hShortCal,ht]
  have hLlong (I : Finset ℕ) (hI : I⊆range (L+3)) (hI' : ∀ k∈I,5≤k) :
      (∑ k∈I,|q^(k+1)*(forestCoreCatalogLength G₀ (k+1)).card-μ^(k+1)/(2*((k:ℝ)+1))|)
        ≤200*e+5000000000000*R^(-29/50:ℝ) := by
    have ht := native_pgw_long_physical_budget G₀ R B q lam μ (1/4) (136*e) ψ hR1 (by positivity)
      hB0 hq hLam hμ (by norm_num) le_rfl (by positivity)
      (by simpa only [Fintype.card_coe] using hHhi) hM.2.2.1 hM.2.2.2.1 hUD hUC hν hμg
      I (L+3) hI hI' hRet
      (fun f=>(hM.2.2.2.2.2 f).trans (mul_le_mul_of_nonneg_right hSG (by unfold forestPerronMass; positivity)))
      hTrace'
    have htC : 64*|q*lam-μ|/δ≤64*e := by
      apply (div_le_iff₀ (show 0<δ by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left hCal' (show (0:ℝ)≤64 by norm_num)]
    unfold δ at htC
    linarith only [ht,htC]
  have ht := native_pgw_intensity_short_long_join G₀ q μ L (12800*e+49152*δ)
    (200*e+5000000000000*R^(-29/50:ℝ)) (by positivity) hShort hLlong
  unfold δ at ht
  linarith only [ht,he]

#print axioms native_0795_actual_cyclic_rate_l1_raw_roster
end
end JSP960.CriticalQuery.FixedSample

