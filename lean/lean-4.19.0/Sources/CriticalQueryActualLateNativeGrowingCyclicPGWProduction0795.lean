module

public import CriticalQueryActualLateNativeCyclicPGWFinite0795
public import CriticalQueryActualLateNativeGrowingCyclicPGWHoleRMS
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM
open scoped Classical Topology
noncomputable section
universe u

set_option maxHeartbeats 8000000 in
theorem native_0795_actual_stopped_planted_physical_to_pgw_raw_roster
    (A ε : ℝ) (hA : 0<A) (hε : 0<ε) :
    ∃ η>0,∀ᶠ n : ℕ in atTop,∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z

    let T := nativeDensityTunedHorizon n a
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    nativeRMSHostBad n η z=false → terminalHostP3Bad n 1 z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let G₀ := G.comap (Subtype.val : ↥H→Fin n)
      let μ := (F.quota:ℝ)*nativeActualTerminalQ n z
      let τ := nativePlantedHorizon0795 A R
      let hn : F.quota≤Fintype.card ↥H := by simpa only [Fintype.card_coe] using F.valid
      ∃ lam>0,∃ ψ : ↥H→ℝ,∃ hμ0 : 0≤μ,
      let ν := (F.quota:ℝ)/H.card*lam
      let rb := 2*(12288/R^2)/(1-ν)
      (∀ x,1/2≤ψ x∧ψ x≤2) ∧ (∀ x,(∑ y,forestAdjMatrix G₀ x y*ψ y)=lam*ψ x) ∧
      R^(-41/200:ℝ)/128≤1-ν ∧ 1-ν≤(9/2)*R^(-41/200:ℝ) ∧
      |ν-μ|≤η*R^(-41/200:ℝ) ∧
      (∀ x y : ↥H,∀ l≥3,forestKernelIterate univ (forestPerronTransition
        (forestAdjMatrix G₀) lam ψ) (forestPointAtom y) l x≤12288/R^2) ∧
      ∀ (Ω : Type u) [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω)
        (K : Ω→Finset ↥H) (d : ↥H),
        (∀ ω,((K ω).card:ℝ)≤R^(21/100:ℝ))→
        (∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤rb)→
        EventTVBound (nativeCyclicPhysicalCanvas P G₀ K F.quota τ hn d).mass
          (nativeCyclicIdealPgwCanvas P G₀ K F.quota ⌈2*R⌉₊ τ d μ hμ0).mass
          (3221225472/A+ε) := by
  obtain ⟨η,hη,hComp⟩ := native_0795_planted_physical_to_pgw_uniform A ε hA hε
  refine ⟨η,hη,?_⟩
  have hS : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hPow := (hS.eventually (native_eventual_power_domination 2 (1/2000) (1/200) (by norm_num)))
  filter_upwards [hS.eventually hComp,hPow,native_0795_stopped_cyclic_production_bounds_raw_roster η hη,
    native_0795_actual_cyclic_pgw_hole_rows_raw_roster η hη,eventually_ge_atTop (1:ℕ)] with n hComp hPow hModes hRows hn
  intro z r R a G T hRaw hGate hP3 hU j hr hj w hw hStop F H G₀ μ τ hQuota
  let D := forestActualMeanDegree H G
  let : DecidableRel G₀.Adj := fun x y=>inferInstanceAs (Decidable (G.Adj x.val y.val))
  let B := nativeFIFOCap n (1/4000)
  obtain ⟨hL,hH,hkL,hkU,_,lam,ψ,hLam,hψ,hEv,hCal,hGap,hGapU,hRet⟩ :=
    hModes z r hRaw hGate hP3 hU j hr hj w hw hStop
  obtain ⟨hD,hDU,hμ,_,hMuCal,hDeg,hRMS⟩ := hRows z r hRaw hGate hP3 hU j hr hj w hw hStop
  have hR0 : 0<R := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hR1 : 1≤R := by
    unfold R
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast hn)
  have hB : (B:ℝ)≤R^(1/200:ℝ) := by
    have hh : (n:ℝ)^(1/4000:ℝ)=R^(1/2000:ℝ) := by
      unfold R
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity : 0≤(n:ℝ))]
      norm_num
    have h : 1≤R^(1/2000:ℝ) := Real.one_le_rpow hR1 (by norm_num)
    have hi : (B:ℝ)≤(n:ℝ)^(1/4000:ℝ)+1 := by
      unfold B nativeFIFOCap
      exact (Nat.ceil_lt_add_one (by positivity : 0≤(n:ℝ)^(1/4000:ℝ))).le
    have hNum : 2*R^(1/2000:ℝ)≤R^(1/200:ℝ) := hPow
    linarith only [h,hi,hh,hNum]
  have hCode₀ := (native_fifo_host_gate_extract z ((Bool.or_eq_false_iff.mp hGate).1)).2.2
  have hMono := (native_cyclic_induced_degrees_codegrees_mono G H).2
  have hCode (x y : ↥H) (hxy : x≠y) : (hostHits G₀ x (neighbors G₀ y)).card≤B := by
    apply (hMono x y).trans
    have hx : x.val≠y.val := fun e=>hxy (Subtype.ext e)
    have hh := hCode₀ x.val y.val
    rw [codegreeOff,ite_eq_right hx] at hh
    exact Nat.cast_le.mp hh
  have hTF := native_cyclic_induced_triangle_free G H (physical_terminal_sampleHost_isTriangleFree n z)
  have hl : 0<lam := (show 0<R/8 by positivity).trans_le hLam
  have hμ0 : 0≤μ := (show 0≤(1:ℝ)/64 by norm_num).trans hμ
  let ν := (F.quota:ℝ)/H.card*lam
  have ha' : a-1=(-41/200:ℝ) := by norm_num [a]
  have hGap' : R^(-41/200:ℝ)/128≤1-ν := by
    rw [←ha']
    exact hGap
  have hGapU' : 1-ν≤(9/2)*R^(-41/200:ℝ) := by rw [←ha']; exact hGapU
  have hCal' : |ν-μ|≤η*R^(-41/200:ℝ) := by rw [←ha']; exact hCal
  refine ⟨lam,hl,ψ,hμ0,hψ,hEv,hGap',hGapU',hCal',hRet,?_⟩
  intro Ω _ _ P K d hSeed hRoot
  have hL' : R^2/2≤(Fintype.card ↥H:ℝ) := by rw [Fintype.card_coe]; exact hL
  have hH' : (Fintype.card ↥H:ℝ)≤R^2 := by rw [Fintype.card_coe]; exact hH
  have hCal₀ : |((F.quota:ℝ)/Fintype.card ↥H)*D-μ|≤η*R^(-41/200:ℝ) := by
    rw [Fintype.card_coe]
    exact hMuCal
  have hRMS' : (∑ x : ↥H,(degreeReal G₀ x/D-1)^2)≤(Fintype.card ↥H:ℝ)*η*R^(-41/100:ℝ) := by
    rw [Fintype.card_coe]
    exact hRMS
  have hGap₀ : R^(-41/200:ℝ)/128≤1-((F.quota:ℝ)/Fintype.card ↥H)*lam := by
    rw [Fintype.card_coe]
    exact hGap'
  have hRoot₀ (x : ↥H) : pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤
      2*(12288/R^2)/(1-((F.quota:ℝ)/Fintype.card ↥H)*lam) := by
    rw [Fintype.card_coe]
    exact hRoot x
  exact hComp ↥H Ω G₀ hTF P K F.quota B hQuota d D μ lam ψ hL' hH' hkL hkU
    hSeed hD hDU hμ hμ0 hCal₀ hDeg hRMS' hB hCode hl hψ hEv hGap₀ hRoot₀

#print axioms native_0795_actual_stopped_planted_physical_to_pgw_raw_roster
end
end JSP960.CriticalQuery.FixedSample


