module

public import CriticalQueryActualLateNativeCyclicPGWCompose
public import CriticalQueryActualLateNativeGrowingCyclicPGWActualProfile0795
public import CriticalQueryActualLateNativeGrowingCyclicPGWProduction0795
public import CriticalQueryActualLateNativeGrowingCyclicTruePlantedSharedHorizon0795
public import CriticalQueryActualLateNativeCyclicPGWSeedExpectation
public import CriticalQuerySeededReferenceNumeric0795
@[expose] public section

/-! The two actual `.795` residual cyclic marginals, on the literal
first-late-empty tape and at the same observed terminal activity. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM JSP960.TerminalDegreeAdaptive
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 14000000 in
theorem native_0795_actual_stopped_cyclic_marginals_raw_roster
    (ε : ℝ) (hε : 0<ε) :
    ∃ η>0, ∃ e>0, ∀ᶠ n : ℕ in atTop,∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z

    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    nativeRMSHostBad n η z=false → nativeRMSHostBad n e z=false →
    terminalHostP3Bad n e z=false → nativeCyclicTraceBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (hq : 0<q) (h1 : q<1) (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let K := nativeResidualCoreLengths0795 n
      ∀ d : Fin n, EventTVBound
        (mapLaw (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
          (nativeLabelledCycleKey F.quota K)).mass
        (nativeReferenceCycleKeyLaw F.quota K q hq h1).mass ε := by
  let b : ℝ := min (ε/32) (1/8)
  let A : ℝ := 17179869184/b
  have hb : 0<b := lt_min (by positivity) (by norm_num)
  have hA : 0<A := by unfold A; positivity
  have Ab : 17179869184/A=b := by unfold A; field_simp
  have Ap : 805306368/A≤min (b/8) (1/2) := by
    have h := (div_le_div_of_nonneg_right (by norm_num : (805306368:ℝ)≤17179869184/8) hA.le)
    rw [div_right_comm,Ab] at h
    exact le_min h (h.trans (by have hh := min_le_right (ε/32) (1/8:ℝ); linarith only [hh]))
  have Ar : 8192/A≤b/4 := by
    have h := div_le_div_of_nonneg_right (by norm_num : (8192:ℝ)≤17179869184/4) hA.le
    rwa [div_right_comm,Ab] at h
  have Apf : 3221225472/A≤b := (div_le_div_of_nonneg_right (by norm_num) hA.le).trans_eq Ab
  have As : 402653184/A≤b := (div_le_div_of_nonneg_right (by norm_num) hA.le).trans_eq Ab
  obtain ⟨η,hη,hPhysical⟩ := native_0795_actual_stopped_planted_physical_to_pgw_raw_roster A b hA hb
  obtain ⟨e,he,heU,hProfile⟩ := native_0795_actual_clean_ring_profile_close_raw_roster b hb
  obtain ⟨κ,hκ,hReference⟩ := native_0795_reference_cyclic_canonical_complete A b hA hb Ar
  refine ⟨η,hη,e,he,?_⟩
  have hS : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hPhysical,hProfile,hS.eventually hReference,
    native_0795_actual_stopped_cyclic_key_to_planted_fixed_raw_roster A b η hA hb hη Ap,
    native_0795_stopped_cyclic_production_bounds_raw_roster η hη,
    native_stopped_hole_density_raw_roster (159/200) η (by norm_num) (by norm_num) hη,
    hS.eventually (native_0795_cyclic_clean_packet_production b hb),
    hS.eventually (seeded_reference_0795_pointwise_debt A b hA hb),
    hS.eventually (native_cyclic_packet_numeric_tails A b hA hb),
    hS.eventually (native_eventual_power_domination 4 (21/100) 1 (by norm_num)),
    hS.eventually (eventually_ge_atTop (4:ℝ))] with n hPhysical hProfile hReference
      hPlanted hWindow hDensity hCleanLaw hNumeric hHorizon hSmallSeed hR
  intro z r R a G T q hRaw hGate hSpecProfile hP3 hTrace hU hq h1 j hr hj w hw hStop F K d
  let H := F.state.unseen
  let G₀ := G.comap (Subtype.val : ↥H→Fin n)
  let μ := (F.quota:ℝ)*q
  let M := nativeResidualCoreCut0795 n
  let L := M-3
  let σ := R^(21/100:ℝ)
  let τ := nativePlantedHorizon0795 A R
  let W := ⌈2*R⌉₊
  let k := F.quota
  have hP3n := native_terminal_p3_bad_mono z (show e≤1 by linarith only [heU]) hP3
  have hR0 : 0<R := by linarith only [show 4≤R from hR]
  have hTF := native_cyclic_induced_triangle_free G H (physical_terminal_sampleHost_isTriangleFree n z)
  obtain ⟨hHoleLo,hHoleHi,hRLo,hRHi,hDegrees,_,_⟩ :=
    hWindow z r hRaw hGate hP3n hU j hr hj w hw hStop
  have hVlo : R^2/2≤(Fintype.card ↥H:ℝ) := by simpa only [Fintype.card_coe] using hHoleLo
  have hVhi : (Fintype.card ↥H:ℝ)≤R^2 := by simpa only [Fintype.card_coe] using hHoleHi
  have hk : 0<k := Nat.cast_pos.mp ((show 0<R/2 by positivity).trans_le hRLo)
  have hkV : k≤Fintype.card ↥H := by simpa only [Fintype.card_coe] using F.valid
  have hDeg (x : ↥H) : degreeReal G₀ x≤2*R :=
    (Nat.cast_le.mpr ((native_cyclic_induced_degrees_codegrees_mono G H).1 x)).trans (hDegrees x.val)
  obtain ⟨hDegGate,hSpecGate,_⟩ := native_fifo_host_gate_extract z (Bool.or_eq_false_iff.mp hGate).1
  obtain ⟨_,_,hGapMu,hGapUpper,_⟩ := hDensity z r hRaw hDegGate hSpecGate hU j hr hj w hw hStop
  have hgμ : R^(-41/200:ℝ)/128≤1-μ := by
    have h : R^(-41/200:ℝ)/128≤R^(-41/200:ℝ)/64 := by gcongr; norm_num
    exact h.trans (by simpa only [show (159/200:ℝ)-1=-41/200 by norm_num] using hGapMu)
  have hμLt : μ<1 := sub_pos.mp ((show 0<R^(-41/200:ℝ)/128 by positivity).trans_le hgμ)
  have hμUp : 1-μ≤3*R^(-41/200:ℝ) := by
    simpa only [show (159/200:ℝ)-1=-41/200 by norm_num] using hGapUpper
  obtain ⟨hτ,hτR,hW,hEach⟩ := hNumeric k q hq hRLo hRHi hμLt
  obtain ⟨_,_,_,hτLo,_,_,_,_,_⟩ := hHorizon
  obtain ⟨lam,hlam,ψ,hμ,hψ,_,hνLower,_,_,hRet,hPhysical'⟩ :=
    hPhysical z r hRaw hGate hP3n hU j hr hj w hw hStop
  let ν := (k:ℝ)/Fintype.card ↥H*lam
  have hνEq : ν=(k:ℝ)/H.card*lam := by unfold ν; rw [Fintype.card_coe]
  have hgν : R^(-41/200:ℝ)/128≤1-ν := by rw [hνEq]; exact hνLower
  have hνLt : ν<1 := sub_pos.mp ((show 0<R^(-41/200:ℝ)/128 by positivity).trans_le hgν)
  have hψPos (x : ↥H) : 0<ψ x := (show (0:ℝ)<1/2 by norm_num).trans_le (hψ x).1
  obtain ⟨d₀,hPlanted'⟩ := hPlanted z r hRaw hGate hP3n hU j hr hj w hw hStop
  let u := forestCoreNativeActivity G₀ K k
  let hu := forest_core_native_activity_nonneg G₀ K k
  let P := piLaw (fun C=>window (u C) (hu C) 2)
  let good := NativeCyclicCleanPacket G₀ K σ
  obtain ⟨hp : 0<eventProb P good,hBad,hIncl⟩ :=
    hCleanLaw ↥H G₀ k lam ψ hVlo hVhi hRHi hDeg hlam hψPos hgν (fun x l hl=>hRet x x l hl)
  let Ω := {x : ForestCorePacket ↥H // good x}
  let P₀ : FiniteLaw Ω := nativeCyclicLawOnGood P good hp
  let S : Ω→Finset ↥H := fun x=>nativePacketSeed x.val
  have hCard (x : Ω) : ((S x).card:ℝ)≤σ := x.property.2.2.2.2
  have hSeed (x : Ω) : (S x).card<k∧(S x).card≤τ := by
    have h : 4*σ≤R := by simpa only [Real.rpow_one] using hSmallSeed
    have hs : σ<R/2 := by linarith only [h,hR0]
    have hτReal : σ≤(τ:ℝ) := by
      have hsH : σ≤A*R^(41/100:ℝ) := by
        have htS : σ≤R^(41/100:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [show 4≤R from hR]) (by norm_num)
        have hA1 : 1≤A := (le_div_iff₀ hb).mpr (by
          have h₀ := min_le_right (ε/32) (1/8:ℝ)
          change b≤1/8 at h₀
          linarith only [h₀])
        exact htS.trans (by
          have hh := mul_le_mul_of_nonneg_right hA1 (show 0≤R^(41/100:ℝ) by positivity)
          simpa only [one_mul] using hh)
      exact hsH.trans hτLo
    exact ⟨Nat.cast_lt.mp ((hCard x).trans_lt (hs.trans_le hRLo)),
      Nat.cast_le.mp ((hCard x).trans hτReal)⟩
  have hPBound (x : ↥H) :
      pathMean P₀ (fun w=>if x∈S w then (1:ℝ) else 0)≤2*(12288/R^2)/(1-ν) := by
    exact (hIncl x).trans_eq (by ring)
  let cap := pathMean P₀ (fun w=>((S w).card:ℝ))
  have hMean : cap≤24576/(1-ν) :=
    native_packet_seed_mean_of_site_bounds P₀ S R ν hR0 hνLt hVhi hIncl
  have hMeanCost : cap/((1-μ)*(τ:ℝ))≤402653184/A :=
    native_packet_seed_0795_reach_debt P₀ S R A μ ν τ hR0 hA hτLo hgμ hgν hMean
  have hShort := native_clean_packet_catalogue_change G₀ hTF M k σ
  have hShortClean (x : Ω) : NativeCyclicCleanPacket G₀ (nativePGWCatalog L) σ x.val :=
    congrFun hShort.2 x.val ▸ x.property
  have hLaw (a₁ a₂ : Finset ↥H→ℝ) (h₁ : ∀ C,0≤a₁ C) (h₂ : ∀ C,0≤a₂ C)
      (heq : a₁=a₂) : piLaw (fun C=>window (a₁ C) (h₁ C) 2)=
        piLaw (fun C=>window (a₂ C) (h₂ C) 2) := by subst a₂; rfl
  let P' := piLaw (fun C=>window (forestCoreNativeActivity G₀ (nativePGWCatalog L) k C)
      (forest_core_native_activity_nonneg G₀ (nativePGWCatalog L) k C) 2)
  have hPE : P=P' := hLaw _ _ _ _ hShort.1
  let pProfile := fun x : Ω=>nativePhysicalCyclicProfile k L x.val
  have hProfiles : EventTVBound (mapLaw P₀ pProfile).mass
      (nativeCyclicCanonicalCountLaw k L μ hμ).mass (b+eventProb P (fun x=>¬good x)) := by
    have hAux (P₁ : FiniteLaw (ForestCorePacket ↥H)) (hE : P₁=P') (hpos : 0<eventProb P₁ good) :
        EventTVBound (mapLaw (nativeCyclicLawOnGood P₁ good hpos) pProfile).mass
          (nativeCyclicCanonicalCountLaw k L μ hμ).mass (b+eventProb P₁ (fun x=>¬good x)) := by
      subst P₁
      exact hProfile z r hRaw hSpecProfile hP3 hTrace hU j hr hj w hw hStop hμ good hpos
    exact hAux P hPE hp
  let phys := nativeCyclicPhysicalCanvas P₀ G₀ S k τ hkV d₀
  let pgw := nativeCyclicIdealPgwCanvas P₀ G₀ S k W τ d₀ μ hμ
  have hPhysicalKey : EventTVBound (mapLaw phys nativeCyclicKeyOfCanvas).mass
      (mapLaw pgw nativeCyclicKeyOfCanvas).mass (3221225472/A+b) :=
    eventTVBound_pushMass (hPhysical' Ω P₀ S d₀ hCard (fun x=> by
      have h := hPBound x
      rw [hνEq] at h
      exact h)) nativeCyclicKeyOfCanvas
  have hPlantedClean := native_clean_packet_raw_to_physical_key G₀ k τ hkV d₀ u hu good
    (fun x hx=>(hSeed (⟨x,hx⟩ : Ω)).1.le) hp
  have hCommon := native_clean_physical_pgw_packets_to_canonical G₀ P₀
    (Subtype.val : Ω→ForestCorePacket ↥H) k L W τ hk hτ hτR hW q hq h1 hμLt d₀ σ
    (b+eventProb P (fun x=>¬good x)) cap (le_refl _) hShortClean hSeed hProfiles
  have hCommon' := native_ideal_canvas_option_to_bare_pgw pgw hCommon
  have hM : σ≤(M:ℝ) := Nat.le_ceil _
  have hRef := hReference k M q μ hq h1 hμ hRLo hM hgμ hμUp hgμ
    (show |μ-(k:ℝ)*q|≤κ*R^(-41/200:ℝ) from by
      change |μ-μ|≤_
      rw [sub_self,abs_zero]
      positivity)
  rw [←native_reference_cyclic_catalogue_remove_three] at hRef
  have hRef' : EventTVBound (nativeCyclicCanonicalPgw k W τ L μ hμ).mass
      (nativeReferenceCycleKeyLaw k K q hq h1).mass b := by
    intro C
    rw [abs_sub_comm]
    exact hRef C
  rw [native_host_hole_labelled_default_invariant G F.state.unseen F.quota F.valid d d₀.val]
  have h0 := hEach 0
  simp only [Nat.cast_zero,zero_div,add_zero] at h0
  intro B
  have h := eventTVBound_triangle hPlanted' (eventTVBound_triangle hPlantedClean
    (eventTVBound_triangle hPhysicalKey (eventTVBound_triangle hCommon'
      hRef'))) B
  exact h.trans (by
    have hεb : b≤ε/32 := min_le_left _ _
    change seededReferenceProductionDebt k 0 τ W τ q μ+(τ:ℝ)^2*q≤b at h0
    change b+(eventProb P (fun x=>¬good x)+(3221225472/A+b+
      ((b+eventProb P (fun x=>¬good x))+3*(seededReferenceProductionDebt k 0 τ W τ q μ+
        (τ:ℝ)^2*q+cap/((1-μ)*(τ:ℝ)))+b)))≤ε
    have hBad' : eventProb P (fun x=>¬good x)≤b := hBad
    have hDebt : seededReferenceProductionDebt k 0 τ W τ q μ+(τ:ℝ)^2*q+
        cap/((1-μ)*(τ:ℝ))≤2*b := (add_le_add h0 hMeanCost).trans (by linarith only [As])
    linarith only [hBad',Apf,hDebt,hεb,hb])

#print axioms native_0795_actual_stopped_cyclic_marginals_raw_roster
end
end JSP960.CriticalQuery.FixedSample



