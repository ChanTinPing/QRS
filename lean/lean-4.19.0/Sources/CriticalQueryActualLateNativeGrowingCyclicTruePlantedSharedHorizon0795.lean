module

public import CriticalQueryActualLateNativeCyclicTruePlantedHorizon0795
public import CriticalQueryActualLateNativeGrowingCyclicPhysicalPerronGate
public import CriticalQueryActualLateNativeCyclicHoleReadout
public import CriticalQueryActualLateNativeLongCoreProduction
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 6500000 in
theorem native_0795_actual_stopped_cyclic_key_to_planted_fixed_raw_roster
    (A ε η : ℝ) (hA : 0<A) (hε : 0<ε) (hη : 0<η)
    (hBudget : 805306368/A≤min (ε/8) (1/2)) :
    ∀ᶠ n : ℕ in atTop,∀ (z : OriginalRank n) (r : ℕ),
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
      let K := nativeResidualCoreLengths0795 n
      let τ := nativePlantedHorizon0795 A R
      let hK : F.quota≤Fintype.card ↥H := by simpa only [Fintype.card_coe] using F.valid
      let u := forestCoreNativeActivity G₀ K F.quota
      let Q := forestCorePlantedDecoratedTapeLaw G₀ u
        (forest_core_native_activity_nonneg G₀ K F.quota) F.quota hK τ
      ∃ d : ↥H, EventTVBound
        (mapLaw (nativeHostHoleLabelledLaw G H F.quota F.valid d.val)
          (nativeLabelledCycleKey F.quota K)).mass
        (applyFiniteRandomKernel Q (nativeCyclicTapeKeyPlacement G₀ F.quota hK d τ)).mass ε := by
  have hComp := native_0795_labelled_cyclic_key_to_planted_packet_fixed A ε hA hε hBudget
  have hs : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hPow := (hs.eventually (native_eventual_power_domination 2 (1/2000) (1/200) (by norm_num)))
  filter_upwards [hs.eventually hComp, hPow, native_0795_stopped_cyclic_production_bounds_raw_roster η hη,
    eventually_ge_atTop (1:ℕ)] with n hComp hNum hGate hn
  intro z r R a G T hRaw hRMS hP3 hU j hr hj w hw hs
  dsimp only
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let G₀ := G.comap (Subtype.val : ↥H→Fin n)
  let : DecidableRel G₀.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  let B := nativeFIFOCap n (1/4000)
  have hR0 : 0<R := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hR1 : 1≤R := by
    unfold R
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hn)
  have hB : (B:ℝ)≤R^(1/200:ℝ) := by
    have hh : (n:ℝ)^(1/4000:ℝ)=R^(1/2000:ℝ) := by
      unfold R
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity : 0≤(n:ℝ))]
      norm_num
    have h : 1≤R^(1/2000:ℝ) := Real.one_le_rpow hR1 (by norm_num)
    have hi : (B:ℝ)≤(n:ℝ)^(1/4000:ℝ)+1 := by
      unfold B nativeFIFOCap
      exact (Nat.ceil_lt_add_one (by positivity : 0≤(n:ℝ)^(1/4000:ℝ))).le
    have hNum' : 2*R^(1/2000:ℝ)≤R^(1/200:ℝ) := hNum
    linarith only [h,hi,hh,hNum']
  obtain ⟨hLo,hHi,hqLo,hqHi,hDeg,lam,ψ,hLam,hψ,hEv,_,hGap,_,hRet⟩:=
    hGate z r hRaw hRMS hP3 hU j hr hj w hw hs
  have hH : H.Nonempty := by
    apply card_pos.mp
    exact Nat.cast_pos.mp ((show 0<R^2/2 by positivity).trans_le hLo)
  let d : ↥H := ⟨hH.choose,hH.choose_spec⟩
  refine ⟨d,?_⟩
  have hCode₀ := (native_fifo_host_gate_extract z ((Bool.or_eq_false_iff.mp hRMS).1)).2.2
  obtain ⟨hDegM,hCodeM⟩ := native_cyclic_induced_degrees_codegrees_mono G H
  have hCode (x y : ↥H) (hxy:x≠y) : (hostHits G₀ x (neighbors G₀ y)).card≤B := by
    apply (hCodeM x y).trans
    have hxy' : x.val≠y.val:=fun e=>hxy (Subtype.ext e)
    have h := hCode₀ x.val y.val
    rw [codegreeOff,ite_eq_right hxy'] at h
    exact Nat.cast_le.mp h
  have hDegrees (x : ↥H) : degreeReal G₀ x≤2*R := by
    exact (Nat.cast_le.mpr (hDegM x)).trans (hDeg x.val)
  have hTF := native_cyclic_induced_triangle_free G H (physical_terminal_sampleHost_isTriangleFree n z)
  have hv : F.quota≤Fintype.card ↥H := by simpa only [Fintype.card_coe] using F.valid
  let : Fintype (Fin F.quota↪↥H) := Fintype.ofFinite _
  let : Nonempty (Fin F.quota↪↥H) := ⟨(Fin.castLEEmb hv).trans (Fintype.equivFin ↥H).symm.toEmbedding⟩
  have hEq := native_cyclic_labelled_hole_comap_univ G H F.quota F.valid d
  have hnLam : 0<lam := (show 0<R/8 by positivity).trans_le hLam
  have hGap' : R^(-41/200:ℝ)/128≤1-((F.quota:ℝ)/Fintype.card ↥H)*lam := by
    rw [show (-41/200:ℝ)=159/200-1 by norm_num,Fintype.card_coe]
    exact hGap
  have hHlo : R^2/2≤(Fintype.card ↥H:ℝ) := by simpa only [Fintype.card_coe] using hLo
  have hHhi : (Fintype.card ↥H:ℝ)≤R^2 := by simpa only [Fintype.card_coe] using hHi
  have hEv' (x : ↥H) : (∑ y,forestAdjMatrix G₀ x y*ψ y)=lam*ψ x := hEv x
  have hRet' (x : ↥H) (l : ℕ) (hl : 3≤l) : forestKernelIterate univ
      (forestPerronTransition (forestAdjMatrix G₀) lam ψ) (forestPointAtom x) l x≤12288/R^2 := by
    exact hRet x x l hl
  have h := hComp ↥H G₀ hTF F.quota B hv d lam ψ hHlo hHhi hqLo hqHi hDegrees hB
    hCode hnLam hψ hEv' hGap' hRet'
  dsimp only at hEq
  rw [hEq]
  exact h

#print axioms native_0795_actual_stopped_cyclic_key_to_planted_fixed_raw_roster
end
end JSP960.CriticalQuery.FixedSample



