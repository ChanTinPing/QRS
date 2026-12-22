module

public import TrueFourCycleSameMOrdinaryThickRawRank
@[expose] public section

/-! Source-only actual guarded pre-state instantiation through the
quarter cut; every bound concerns the reached host before its next
literal accepted removal. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter Asymptotics JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1400000 in
theorem eventually_ordinary_actual_thick_raw_step_rates {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop,∀ r i : ℕ,i<actualCut (1/4:ℝ) n → ∀ G,ordinaryThickGood n r a i G →
      let p := sharedBFLp n i
      let P := (n:ℝ)^(1/1000:ℝ)
      let T := physicalCompleteOffers n
      |ordinaryLiveMean T (fun j S t=>ordinaryThickRawScore n (j+1) (removeOffer S t)-
        ordinaryThickRawScore n j S) i G|≤1073741824*
        (P^3*(n:ℝ)^(-(5/4:ℝ))*p^(-(7/2:ℝ))+(n:ℝ)^(-(1:ℝ))*p^(-(2:ℝ))) ∧
      (∀ t∈liveProposals T G,
        |ordinaryThickRawScore n (i+1) (removeOffer G t)-ordinaryThickRawScore n i G|≤262144*p⁻¹) := by
  let W₀ := bflSignedWeight canonicalBFLM 1 0
  let β := longInjectiveSlack+1/10000
  have hβ : 0≤β := by unfold β; linarith only [longInjective_exponents.1]
  have hβ' : β<(1/1000:ℝ) := by
    norm_num [β,longInjectiveSlack,longInjectiveGradGain,terminalUniformDegreeExponent,
      terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hLog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)
  have hLogp := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/10000 by norm_num)).bound (show (0:ℝ)<1 by norm_num))
  filter_upwards [degree_gate_true_prefix_scale ha,
    eventual_const_rpow_absorption (c:=384*W₀+2) hβ',hLog,hLogp,eventually_ge_atTop (12:ℕ)]
    with n hScale hAbs hLog hLogp hn
  change 1≤Real.log (n:ℝ) at hLog
  intro r i hi G hg p P T
  let N := (n:ℝ)
  let M := (n.choose 2:ℝ)
  let m := (G.toFinset.card:ℝ)
  let d := N*p
  let h := N*p^2
  let k := √h
  let x := 3/m
  let w := (ordinaryNominalCenter n/p)^4
  let δ := longInjectiveDelta n i
  let F₀ := 4096*P^3*d/√k
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast (show 1≤n by omega)
  have hN12 : 12≤N := by unfold N; exact_mod_cast hn
  have hN0 : 0<N := zero_lt_one.trans_le hN
  have hI : i≤lowerCommonSteps n := hi.le.trans (ordinary_quarter_cut_le_shared n (by omega))
  have hp : 0<p := native_degree_grid_p_pos hn hI
  have hp1 : p≤1 := longInjective_p_le_one hn
  have hh : 1≤h := (native_moving_stripe_pointwise n hn i hI).1
  have hk : 1≤k := (Real.le_sqrt (by norm_num) (zero_le_one.trans hh)).mpr (by simpa only [one_pow] using hh)
  have hk2 : k^2=h := Real.sq_sqrt (zero_le_one.trans hh)
  have hkPos : 0<k := zero_lt_one.trans_le hk
  have hdk : k=√N*p := by unfold k h; rw [Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le]
  have hd2 : d^2=N*k^2 := by rw [hk2]; unfold d h; ring
  have hd : 1≤d := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by unfold d; positivity)
    rw [hd2]
    simpa only [one_pow] using one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hk)
  have hP : 1≤P := Real.one_le_rpow hN (by norm_num)
  have hM : 0<M := by change (0:ℝ)<(n.choose 2:ℝ); exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hM4 : N^2/4≤M := by
    unfold N M
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg hN0.le (show 0≤(n:ℝ)-2 by linarith only [hN12])]
  have hm : m=M*p := by
    have H := (complete_accepted_geometry hg.1.1.1.1.2.1).2.1
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose] at H
    change (G.toFinset.card:ℝ)=M-3*(i:ℝ) at H
    unfold m
    rw [H]
    change M - 3 * (i:ℝ) = M * ((M - 3 * (i:ℝ)) / M)
    rw [←mul_div_assoc, mul_div_cancel_left₀ _ hM.ne']
  have hm0 : 0<m := by rw [hm]; exact mul_pos hM hp
  have hPfloor : N^(-(1/4:ℝ))≤p := by
    refine (ordinary_quarter_density_floor hn).trans ?_
    unfold p sharedBFLp bflNoiseDensity
    have hii : (i:ℝ)≤(actualCut (1/4:ℝ) n:ℝ) := by exact_mod_cast hi.le
    exact div_le_div_of_nonneg_right (by linarith only [hii]) hM.le
  have hKFloor : N^(1/4:ℝ)≤k := by
    apply (Real.le_sqrt (Real.rpow_nonneg hN0.le _) (zero_le_one.trans hh)).mpr
    change _≤N*p^2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hPfloor 2) hN0.le)
    rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_mul_natCast hN0.le]
    apply le_of_eq
    calc
      _ = N^((1:ℝ)/2) := by congr 1; norm_num
      _ = N^(1:ℝ)*N^(-(1/4:ℝ)*(2:ℕ)) := by
        rw [←Real.rpow_add hN0]
        congr 1
        norm_num
      _ = _ := by rw [Real.rpow_one]
  have hPk : P≤k := (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1/1000:ℝ)≤1/4)).trans hKFloor
  have hx0 : 0≤x := div_nonneg (by norm_num) hm0.le
  have hxb : x≤12/(N^2*p) := by
    have H := div_le_div_of_nonneg_left (show (0:ℝ)≤3 by norm_num)
      (show 0<N^2/4*p by positivity) (show N^2/4*p≤m by rw [hm]; exact mul_le_mul_of_nonneg_right hM4 hp.le)
    exact H.trans_eq (by field_simp [hN0.ne',hp.ne']; ring)
  have hDb : 24≤N^2*p := by
    have hS : (3:ℝ)≤√N := Real.le_sqrt_of_sq_le (by linarith only [hN12])
    have H : N*(√N)≤(N^2)*p := by
      have K := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hN (by norm_num : -(1/2:ℝ)≤ -(1/4:ℝ))).trans hPfloor)
        (sq_nonneg N)
      refine le_trans ?_ K
      rw [Real.sqrt_eq_rpow,←Real.rpow_two N,
        show N*N^(1/2:ℝ)=N^(1:ℝ)*N^(1/2:ℝ) by rw [Real.rpow_one],
        ←Real.rpow_add hN0,←Real.rpow_add hN0]
      apply le_of_eq
      congr 1
      norm_num
    exact (show 24≤N*√N by nlinarith only [mul_le_mul hN12 hS (by norm_num : (0:ℝ)≤3) hN0.le]).trans H
  have hx : x∈Set.Icc 0 (1/2:ℝ) := ⟨hx0,hxb.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [hDb]))⟩
  have hδM : (3/M)*N^2≤12 := by
    have H : 3*N^2/M≤12 := (div_le_iff₀ hM).mpr (by linarith only [hM4])
    convert H using 1
    ring
  have hZ : δ*h=W₀*(n:ℝ)^longInjectiveSlack*k := by
    unfold δ W₀
    rw [longInjective_delta_exact hn hI,←hdk,←hk2]
    unfold longInjectivePower
    field_simp [hkPos.ne']
  have hShape : ¬ordinaryThickBad n i G := hg.2
  have hStrip : longInjectiveStripe n (ordinaryThickState i G) :=
    not_not.mp (fun H=>hShape (Or.inr H))
  have hOK : physicalCompleteStateOK n (ordinaryThickState i G) := hg.1.1.1.1.2.1
  obtain ⟨hNo,_,hGnon,hGeo,hC⟩ := longInjective_actual_live_row hn (ordinaryThickState i G) hI hOK hStrip
  have hδ0 : 0≤δ := by
    unfold δ
    rw [longInjective_delta_exact hn hI,←hdk]
    exact div_nonneg (mul_nonneg longInjective_weight_pos.le (Real.rpow_nonneg hN0.le _)) hkPos.le
  have hPaid : 384*W₀*(n:ℝ)^longInjectiveSlack*Real.log (n:ℝ)+2≤P := by
    have H := hLogp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg (zero_le_one.trans hLog),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at H
    have hw0 : 0≤W₀ := by
      unfold W₀ bflSignedWeight
      exact pow_nonneg (by norm_num : (0:ℝ)≤3) _
    have hpw : 1≤(n:ℝ)^β := Real.one_le_rpow hN hβ
    calc
      _ ≤ 384*W₀*(n:ℝ)^longInjectiveSlack*(n:ℝ)^(1/10000:ℝ)+2*(n:ℝ)^β :=
        add_le_add (mul_le_mul_of_nonneg_left H (mul_nonneg (mul_nonneg (by norm_num) hw0) (Real.rpow_nonneg hN0.le _))) (by linarith only [hpw])
      _ = (384*W₀+2)*(n:ℝ)^β := by unfold β; rw [mul_assoc,←Real.rpow_add hN0]; ring
      _ ≤ _ := hAbs
  have hOffK : 384*δ*Real.log (n:ℝ)*h+2*p≤P*k := by
    calc
      _ = 384*(δ*h)*Real.log (n:ℝ)+2*p := by ring
      _ ≤ (384*W₀*(n:ℝ)^longInjectiveSlack*Real.log (n:ℝ)+2)*k := by rw [hZ]; nlinarith only [hp1,hk]
      _ ≤ _ := mul_le_mul_of_nonneg_right hPaid hkPos.le
  have hδBound : δ*h≤P*k := by
    have H := mul_nonneg (mul_nonneg hδ0 (zero_le_one.trans hh))
      (show 0≤384*Real.log (n:ℝ)-1 by linarith only [hLog])
    nlinarith only [H,hOffK,hp.le]
  have hRow (u : Fin n) : ∑ v,prefixAdjacency G u v≤3*d := by
    rw [prefixAdjacency_row G hNo (fun e he=>(hGeo e he).1) (fun e he=>(hGeo e he).2) u,
      ←degree_gate_inventory_card_eq_degree G hNo]
    have H := (hScale r i G hg.1).2.2.2 u
    simpa [d,N,degreeAuxMass,p,sharedBFLp,bflNoiseDensity,mul_assoc] using H
  have hQ : N*d*h/18≤((liveProposals T G).card:ℝ) := by
    have hpEq : degreeAuxMass n i/degreeAuxMass n 0=p := by simp [degreeAuxMass,p,sharedBFLp,bflNoiseDensity]
    have hhEq : wheelCutDensity n (lowerCommonM₀ n) i=h := by rw [degree_gate_density_physical_prefix,hpEq]
    have H := (hScale r i G hg.1).2.2.1
    rw [hpEq,hhEq] at H
    convert H using 1
    unfold d N
    ring
  have hLive : (liveProposals T G).Nonempty := degree_gate_t4_good_nonempty n hn a ha i G hg.1.1
  have hCode (u v : Fin n) (huv : u≠v) : signedSquare (prefixAdjacency G) u v≤2*h := by
    have H := (ordinary_thick_sharp_host n r i a hn G hg).2 u v huv
    have HB : δ*h≤h := by
      calc
        _ ≤ P*k := hδBound
        _ ≤ k*k := mul_le_mul_of_nonneg_right hPk hkPos.le
        _ = h := by rw [←pow_two,hk2]
    change |signedSquare (prefixAdjacency G) u v-h|≤δ*h at H
    linarith only [(abs_le.mp H).2,HB]
  have hF : |ordinaryThickFlux n T G p|/((liveProposals T G).card:ℝ)≤F₀ :=
    ordinary_thick_actual_occupied_flux n T G (by omega) hGnon p P ⟨hp,hp1⟩ hP hh hd hQ hRow
      (fun u v huv=>(ordinary_thick_host_centered_square hn G hg hLog u v huv).trans hOffK)
      (fun e he=>(hC e (List.mem_toFinset.mp he)).trans hδBound)
  have hw : w≤1/(N^2*p^4) := by
    unfold w
    rw [ordinary_nominal_ratio n i (by omega) hp,inv_pow]
    change (√(2*h)^4)⁻¹≤_
    rw [show √(2*h)^4=(2*h)^2 by rw [show √(2*h)^4=(√(2*h)^2)^2 by ring,Real.sq_sqrt (by positivity)]]
    have H : (h^2)⁻¹=1/(N^2*p^4) := by unfold h; ring
    exact (inv_anti₀ (sq_pos_of_pos (zero_lt_one.trans_le hh)) (by nlinarith only [sq_nonneg h])).trans_eq H
  have hRates := ordinary_quarter_scaled_step_numbers N p P w x hN hp hP (by unfold w; positivity) hx0 hw hxb
  have raw := ordinary_thick_actual_raw_step_ledger n i G hNo hGeo hM ⟨hp,hp1⟩ hm hx hLive hd hh hδM hRow hCode F₀ hF
  exact ⟨raw.1.trans hRates.1,fun t ht=>(raw.2 t ht).trans hRates.2⟩

#print axioms eventually_ordinary_actual_thick_raw_step_rates
end
end JSP960.TrueFourCycle
