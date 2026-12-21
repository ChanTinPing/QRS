module

public import CriticalQueryActualLateNativeCyclicLambdaBound0795
public import CriticalQueryActualLateNativeCyclicJanossyWindow0795
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference
open scoped Topology Classical
noncomputable section
universe u

set_option maxHeartbeats 4900000 in
theorem native_0795_labelled_cyclic_key_to_planted_packet_fixed
    (A ε : ℝ) (hA : 0<A) (hε : 0<ε)
    (hBudget : 805306368/A≤min (ε/8) (1/2)) :
    ∀ᶠ R : ℝ in atTop,∀ (V : Type u) [Fintype V] [DecidableEq V], ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      NoTriangle G → ∀ (r B : ℕ) (hr : r≤Fintype.card V) (d : V)
      (lam : ℝ) (φ : V→ℝ),
      R^2/2≤(Fintype.card V:ℝ)→(Fintype.card V:ℝ)≤R^2→R/2≤(r:ℝ)→(r:ℝ)≤2*R→
      ∀ (hDeg : ∀ x,degreeReal G x≤2*R),
      (B:ℝ)≤R^(1/200:ℝ)→(∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B)→
      0<lam→(∀ x,1/2≤φ x∧φ x≤2)→
      (∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)→
      R^(-41/200:ℝ)/128≤1-((r:ℝ)/Fintype.card V)*lam→
      (∀ x l,3≤l→forestKernelIterate univ
        (forestPerronTransition (forestAdjMatrix G) lam φ) (forestPointAtom x) l x≤12288/R^2)→
      let K := ((range (⌈R^(21/100:ℝ)⌉₊+1)).filter (fun l=>3≤l))
      let T := nativePlantedHorizon0795 A R
      let a := forestCoreNativeActivity G K r
      let Q := forestCorePlantedDecoratedTapeLaw G a (forest_core_native_activity_nonneg G K r) r hr T
      EventTVBound
        (mapLaw (nativeHostHoleLabelledLaw G univ r (by simpa using hr) d)
          (nativeLabelledCycleKey r K)).mass
        (applyFiniteRandomKernel Q (nativeCyclicTapeKeyPlacement G r hr d T)).mass ε := by
  let e := min (ε/8) (1/2)
  have he : 0<e := lt_min (by positivity) (by norm_num)
  have he1 : e≤1 := (min_le_right _ _).trans (by norm_num)
  have he8 : e≤ε/8 := min_le_left _ _
  let C := (1572864:ℝ)
  filter_upwards [native_cyclic_packet_numeric_tails A e hA he,
    native_0795_cyclic_veto_scalars (A+1) 100000 (by positivity) (by norm_num) e he,
    eventually_ge_atTop (4:ℝ)] with R hSc hVSc hR
  intro V _ _ G _ hTF r B hr d lam φ hVlo hVhi hrLo hrHi hDeg hB hCode hlam hφ hev hGap hRet
  let L := R^(21/100:ℝ)
  let M := ⌈L⌉₊
  let K := (range (M+1)).filter (fun l=>3≤l)
  let Δ := ⌈2*R⌉₊
  let T := nativePlantedHorizon0795 A R
  let N := R^2/4
  let a := forestCoreNativeActivity G K r
  let P := piLaw (fun C=>window (a C) (forest_core_native_activity_nonneg G K r C) 2)
  let q := (r:ℝ)/Fintype.card V
  let ν := q*lam
  let b := 12288/R^2
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hV : 0<(Fintype.card V:ℝ) := (show 0<R^2/2 by positivity).trans_le hVlo
  have hr0 : 0<r := Nat.cast_pos.mp ((show 0<R/2 by positivity).trans_le hrLo)
  have hq : 0≤q := by unfold q; positivity
  have hqU : q≤4/R := by
    refine (div_le_div_of_nonneg_right hrHi hV.le).trans ?_
    exact (div_le_div_of_nonneg_left (show 0≤2*R by positivity) (by positivity) hVlo).trans_eq
      (by field_simp;ring)
  have hq1 : q≤1 := hqU.trans ((div_le_iff₀ hR0).mpr (by linarith only [hR]))
  have hνg : R^(-41/200:ℝ)/128≤1-ν := hGap
  have hν1 : ν<1 := by linarith only [hνg,show 0<R^(-41/200:ℝ)/128 by positivity]
  have hLen (l : ℕ) (hl : l∈K) : 3≤l∧l≤M := by
    have hp := mem_filter.mp hl
    exact ⟨hp.2,Nat.le_of_lt_succ (mem_range.mp hp.1)⟩
  have hφ' (x : V) : 0<φ x := by linarith only [(hφ x).1]
  let L₀ := ⌈R^(21/200:ℝ)⌉₊
  obtain ⟨hLr,hM,hTU,hTL,hT0,hRoom,hEta,hPacket,hExtra⟩ := hSc
  have hM' : (M:ℝ)≤2*R^(21/100:ℝ) := hM
  have hB₀ : 0≤b := by unfold b; positivity
  have hB₁ : (Fintype.card V:ℝ)*b≤12288 := by
    have ht := mul_le_mul_of_nonneg_right hVhi hB₀
    exact ht.trans_eq (by unfold b; field_simp)
  obtain ⟨hΛ,_,hSeed⟩ := native_cyclic_perron_packet_budgets G K r M L₀ hLen lam b
    hlam hB₀ φ hφ' hRet hν1
  have hΛ' : (∑ X,a X)≤100000*R^(11/100:ℝ) := by
    refine hΛ.trans ?_
    have h := native_split_cyclic_lambda_bound R hR1 M hM'
    have h' := mul_le_mul hB₁ h (by positivity) (by norm_num : (0:ℝ)≤12288)
    nlinarith only [h',show 0≤R^(11/100:ℝ) by positivity]
  have hPow := native_cyclic_packet_rates_scale R (Fintype.card V) ν hR0 hVhi hνg
  let rb := b/(1-ν)
  have hrb : 0≤rb := div_nonneg hB₀ (sub_pos.mpr hν1).le
  have hRoot (x : V) :
      (∑ U∈(univ : Finset (Finset V)).filter (fun U=>x∈U),a U)≤rb := by
    have hE : (∑ U∈(univ : Finset (Finset V)).filter (fun U=>x∈U),a U)=
        forestBridgeRootWeight (forestCoreCatalogLengths G K) q x := by
      rw [sum_filter]
      unfold forestBridgeRootWeight a forestCoreNativeActivity
      have hFilter : (∑ i∈forestCoreCatalogLengths G K,q^i.card*(if x∈i then 1 else 0))=
          ∑ i∈(univ : Finset (Finset V)).filter (fun F=>F∈forestCoreCatalogLengths G K),
            q^i.card*(if x∈i then 1 else 0) := by
        have hh : forestCoreCatalogLengths G K=univ.filter
            (fun F=>F∈forestCoreCatalogLengths G K) := by ext; simp
        exact congrArg (fun T : Finset (Finset V)=>∑ i∈T,q^i.card*(if x∈i then 1 else 0)) hh
      rw [hFilter,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hI : i∈forestCoreCatalogLengths G K <;> by_cases hx : x∈i <;> simp [hI,hx,q]
    rw [hE]
    exact forest_root_weight_from_return G K M hLen q lam ν b φ hq hlam rfl hν1 hB₀
      (fun x=>(hφ' x).ne') x (hRet x)
  have hVabs : (Fintype.card V:ℝ)*(1+2*R)*rb^2≤R^2*(1+2*R)*(C*R^(-359/200:ℝ))^2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hVhi (by positivity))
      (pow_le_pow_left₀ hrb hPow.1 2) (by positivity) (by positivity)
  have hSquare := native_cyclic_catalogue_square_sum G K r (fun l h=> (hLen l h).1) hq1
  have hDup : (∑ U,(a U)^2)≤(4/R)^3*(100000*R^(11/100:ℝ)) :=
    hSquare.trans (mul_le_mul (pow_le_pow_left₀ hq hqU 3) hΛ' (sum_nonneg
      (fun i _=>forest_core_native_activity_nonneg G K r i)) (by positivity))
  have hPacketPaid : eventProb P (fun w=>¬NativeCyclicCleanPacket G K L w)≤e := by
    have h := native_cyclic_clean_packet_probability G K r L rb (2*R) (by positivity)
      hrb hDeg hRoot
    have hL0 : 0<L := by unfold L; positivity
    have hSeed' : (∑ U,(U.card:ℝ)*a U)/L≤C*R^(41/200:ℝ)/L := by
      apply div_le_div_of_nonneg_right _ hL0.le
      have heq : (∑ i : Finset V,(i.card:ℝ)*a i)=
          ∑ i∈forestCoreCatalogLengths G K,(i.card:ℝ)*q^i.card := by
        rw [show forestCoreCatalogLengths G K=univ.filter
          (fun F=>F∈forestCoreCatalogLengths G K) by ext; simp,sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hI : i∈forestCoreCatalogLengths G K <;> simp [a,forestCoreNativeActivity,hI,q]
      rw [heq]
      exact (forest_core_first_length_intensity G K M hLen q ν
        ((Fintype.card V:ℝ)*b) hq (by positivity) hν1 (by positivity)
        (fun j hj=>native_perron_bounded_return_trace G q lam b hq hlam φ hφ' hRet
          (j+1) (by omega))).trans hPow.2
    exact h.trans ((add_le_add (add_le_add hDup hVabs) hSeed').trans hPacket)
  let f := fun w : ForestCorePacket V=>nativePacketSeed w
  let k := fun w=>r-(f w).card
  have hk : ∀w,k w≤((univ : Finset V)\f w).card := fun w=>by
    unfold k
    rw [card_sdiff (subset_univ _),card_univ]
    exact Nat.sub_le_sub_right hr _
  have hReach : pathMean P (fun w=>sliceMean (univ\f w) (k w)
        (fun X=>if T<(forestPlantedReachSet G (f w∪X) (f w)).card then (1:ℝ) else 0))≤e := by
    have hTpos : 0<(T:ℝ) := Nat.cast_pos.mpr hT0
    have hTlow : A*R^(41/100:ℝ)≤(T:ℝ) := hTL
    have hSum (x : V) : pathMean P (fun w=>if x∈f w then (1:ℝ) else 0)≤rb :=
      (forest_packet_seed_mean (id : Finset V→Finset V) a
        (forest_core_native_activity_nonneg G K r) x).trans (hRoot x)
    have h := forest_planted_averaged_reach_size_tail P G f k hk q lam ν rb hq
      (fun ω=>native_cyclic_planted_site_rate r hr (f ω)) hSum hlam rfl hν1
      hrb φ hφ hev (T:ℝ) hTpos
    simp only [Nat.cast_lt] at h
    refine h.trans ?_
    have hDen : 0<A*R^(41/100:ℝ) := by positivity
    have hGap0 : 0<R^(-41/200:ℝ)/128 := by positivity
    have hB : 4*rb*(Fintype.card V:ℝ)≤4*C*R^(41/200:ℝ) := by
      unfold rb C
      have h := mul_le_mul_of_nonneg_left hPow.2 (show (0:ℝ)≤4 by norm_num)
      calc
        _ = 4*(b/(1-ν)*(Fintype.card V:ℝ)) := by ring
        _ ≤ _ := by
          rw [mul_comm (b/(1-ν)) (Fintype.card V:ℝ)]
          rw [←mul_div_assoc]
          simpa only [mul_assoc] using h
    have hExp : (4*C*R^(41/200:ℝ))/(R^(-41/200:ℝ)/128)=512*C*R^(41/100:ℝ) := by
      rw [div_div_eq_mul_div,div_eq_mul_inv,←Real.rpow_neg hR0.le]
      calc
        _ = 512*C*(R^(41/200:ℝ)*R^(-(-41/200:ℝ))) := by ring
        _ = _ := by rw [←Real.rpow_add hR0]; norm_num
    have hB' : 4*rb*(Fintype.card V:ℝ)/(1-ν)≤512*C*R^(41/100:ℝ) :=
      ((div_le_div_of_nonneg_right hB (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hGap0 hνg)).trans_eq hExp
    have hBound := (div_le_div_of_nonneg_right hB' hTpos.le).trans
      (div_le_div_of_nonneg_left (show 0≤512*C*R^(41/100:ℝ) by positivity) hDen hTlow)
    apply hBound.trans
    have hEq : 512*C*R^(41/100:ℝ)/(A*R^(41/100:ℝ))=805306368/A := by
      unfold C
      field_simp
      ring
    exact hEq.trans_le hBudget
  have hη : L^2/(r:ℝ)≤e := (div_le_div_of_nonneg_left (sq_nonneg L)
    (by positivity : 0<R/2) hrLo).trans hEta
  have hRoom' : N+(T:ℝ)*Δ+L≤Fintype.card V := hRoom.trans hVlo
  have hDeg' (x : V) : (neighbors G x).card≤Δ :=
    Nat.cast_le.mp ((hDeg x).trans (Nat.le_ceil _))
  have hPaid : failMass (forestCorePlantedDecoratedTapeLaw G a
      (forest_core_native_activity_nonneg G K r) r hr T) (ForestCoreJanossyGood G K r hr T e e)≤
        2*e+(T:ℝ)*((T:ℝ)*(B:ℝ)*((r:ℝ)/N)) := by
    refine native_planted_cyclic_janossy_failure_paid G hTF K r T Δ B hr d L N e e (2*e)
      (by unfold N; positivity) (hLr.trans hrLo) hDeg' hCode hRoom' hη ?_
      (by linarith only [hPacketPaid,hReach])
    intro w hw S hS hSS T₁ F hClose
    dsimp only at hClose ⊢
    have hSeedL : ((nativePacketSeed w).card:ℝ)≤2*R^(21/100:ℝ) := by
      have hh := hw.2.2.2.2
      change ((nativePacketSeed w).card:ℝ)≤L at hh
      exact hh.trans (by unfold L; linarith [show 0≤R^(21/100:ℝ) by positivity])
    obtain ⟨hx,hCut,hSmall,hv,hSite,hExp,hNum⟩ :=
      hVSc (Fintype.card V) r T M ((nativePacketSeed w).card:ℝ) (2*R)
      hVlo hrLo hrHi hTU hM' hSeedL (by positivity) le_rfl
    let x := R^(-2/5:ℝ)
    let v := 8/R
    let Λmax := 100000*R^(11/100:ℝ)
    let ζ := R^(1/5:ℝ)/64
    have hLow := native_closed_planted_janossy_veto G r T M hr (Nat.cast_pos.mp hV) K
      hLen w S hS (2*R) (by positivity) hDeg hSS hClose x v Λmax ζ
      (by unfold x; positivity) hx hCut hSmall (by unfold v; positivity) hv hSite hΛ' hExp
    refine le_trans ?_ hLow
    exact mul_le_mul_of_nonneg_right (by dsimp only [x,v,Λmax,ζ]; linarith only [hNum]) (Real.exp_nonneg _)
  have hExtra' : (T:ℝ)*((T:ℝ)*(B:ℝ)*((r:ℝ)/N))≤e := by
    have hN0 : 0≤N := by unfold N; positivity
    have hTn : 0≤(T:ℝ) := Nat.cast_nonneg _
    have hK : 0≤(r:ℝ)/N := by positivity
    have hM := mul_le_mul hB (div_le_div_of_nonneg_right hrHi hN0) hK
      (show 0≤R^(1/200:ℝ) by positivity)
    have hh : (T:ℝ)*((T:ℝ)*(B:ℝ)*((r:ℝ)/N))≤
        (T:ℝ)*((T:ℝ)*R^(1/200:ℝ)*(2*R/N)) :=
      by simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hTn) hTn)
    exact hh.trans hExtra
  have hTV := native_labelled_cyclic_janossy_marginal_tv G K r hr hr0 d T e e he.le he1 he.le
  dsimp only
  intro F
  have hp : failMass (forestCorePlantedDecoratedTapeLaw G
      (forestCoreNativeActivity G K r) (forest_core_native_activity_nonneg G K r) r hr T)
      (ForestCoreJanossyGood G K r hr T e e) ≤ 3*e := by
    change failMass (forestCorePlantedDecoratedTapeLaw G a
      (forest_core_native_activity_nonneg G K r) r hr T)
      (ForestCoreJanossyGood G K r hr T e e) ≤ 3*e
    linarith only [hPaid,hExtra']
  exact (hTV F).trans (by linarith only [hp,he8,hε])

#print axioms native_0795_labelled_cyclic_key_to_planted_packet_fixed
end
end JSP960.CriticalQuery.FixedSample


