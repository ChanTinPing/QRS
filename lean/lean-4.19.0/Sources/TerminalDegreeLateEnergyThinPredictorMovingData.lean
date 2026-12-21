module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualMovingData
public import TerminalDegreeNativeLateRawKnobs
public import TerminalDegreeLateEnergyThinPredictorNoise
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

private theorem thin_late_raw_coefficients (r : ℕ) (X : ℝ) (hX : 1≤X) :
    let P := 10000*X^4
    let K := nativeLateRawKnob r X
    6≤K ∧ 16*(1+(r:ℝ)+4)≤K^2 ∧ 60000*P^6≤K ∧
      nativeThirdJetQ P≤K ∧ nativeThirdJetC P≤K ∧ nativeThirdJetF2 P≤K ∧
      2212*P^4≤K ∧ 2200*X^3≤K ∧ 8*X≤K := by
  intro P K
  let Q := nativeThirdJetQ P
  let C := nativeThirdJetC P
  let F := nativeThirdJetF P
  let F₂ := nativeThirdJetF2 P
  have hX0 : 0≤X := zero_le_one.trans hX
  have hX4 : 1≤X^4 := one_le_pow₀ hX
  have hP : 1≤P := by unfold P; linarith only [hX4]
  have hP0 : 0≤P := zero_le_one.trans hP
  have hQ0 : 0≤Q := by unfold Q nativeThirdJetQ; positivity
  have hQ1 : 1≤Q := by
    have h : 1≤P^6 := one_le_pow₀ hP
    unfold Q nativeThirdJetQ
    linarith only [h]
  have hQF : Q≤F := by
    have h : 1≤P^5 := one_le_pow₀ hP
    unfold F nativeThirdJetF
    exact le_mul_of_one_le_left hQ0 (by linarith only [h])
  have hFF : F≤F₂ := by
    have h : 1≤P^4 := one_le_pow₀ hP
    unfold F₂ nativeThirdJetF2
    exact le_mul_of_one_le_left (hQ0.trans hQF) (by linarith only [h])
  have hCF : C≤F := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (show 3≤5 by norm_num)) hQ0
    change 200000*P^3*Q≤2000000*P^5*Q
    nlinarith only [h,mul_nonneg (pow_nonneg hP0 5) hQ0]
  have hF1 : 1≤F₂ := hQ1.trans (hQF.trans hFF)
  have hr : 0≤(r:ℝ) := Nat.cast_nonneg _
  have hRF : (1:ℝ)≤((r:ℝ)+10)*2 := by linarith only [hr]
  have hFK : F₂≤K := by
    change F₂≤((r:ℝ)+10)*2*F₂
    exact le_mul_of_one_le_left (zero_le_one.trans hF1) hRF
  have hRK : ((r:ℝ)+10)*2≤K := by
    change _≤((r:ℝ)+10)*2*F₂
    exact le_mul_of_one_le_right (zero_le_one.trans hRF) hF1
  have hK2 : 16*(1+(r:ℝ)+4)≤K^2 := by
    have h := pow_le_pow_left₀ (zero_le_one.trans hRF) hRK 2
    refine le_trans ?_ h
    nlinarith only [hr,sq_nonneg (r:ℝ)]
  have hQK : Q≤K := hQF.trans (hFF.trans hFK)
  have hP6 : 60000*P^6≤Q := by
    unfold Q nativeThirdJetQ
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hP0 _)
  have hP4 : 2212*P^4≤Q := by
    have h := pow_le_pow_right₀ hP (show 4≤6 by norm_num)
    unfold Q nativeThirdJetQ
    nlinarith only [h,pow_nonneg hP0 6]
  have hPQ : P≤Q := by
    have h := pow_le_pow_right₀ hP (show 1≤6 by norm_num)
    rw [pow_one] at h
    unfold Q nativeThirdJetQ
    nlinarith only [h,pow_nonneg hP0 6]
  have hXP3 : 2200*X^3≤P := by
    have h := pow_le_pow_right₀ hX (show 3≤4 by norm_num)
    unfold P
    nlinarith only [h,pow_nonneg hX0 4]
  have hXP1 : 8*X≤P := by
    have h := pow_le_pow_right₀ hX (show 1≤4 by norm_num)
    rw [pow_one] at h
    unfold P
    nlinarith only [h,pow_nonneg hX0 4]
  exact ⟨(by linarith only [hRK,hr]),hK2,hP6.trans hQK,hQK,hCF.trans (hFF.trans hFK),hFK,
    hP4.trans hQK,hXP3.trans (hPQ.trans hQK),hXP1.trans (hPQ.trans hQK)⟩

set_option maxHeartbeats 3000000 in
theorem thin_actual_late_raw_knobs (r : ℕ) (v : ℝ) (hv : 0<v) :
    ∀ᶠ n : ℕ in atTop,∀ i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n,
      let X := (n:ℝ)^v
      let P := 10000*X^4
      let K := nativeLateRawKnob r X
      let h := sharedBFLD n i
      6≤K ∧ 16*(1+(r:ℝ)+4)≤K^2 ∧ (r:ℝ)+4≤2*√h ∧
      60000*P^6≤K ∧ nativeThirdJetQ P≤K ∧ nativeThirdJetC P≤K ∧ nativeThirdJetF2 P≤K ∧
      2212*P^4≤K ∧ 2200*X^3≤K ∧ 8*X≤K ∧
      Real.exp 1*(3300*K^11)/2≤(n:ℝ)^(1000*v) := by
  let W : ℝ := ((r:ℝ)+10)*2*((400000000000000000:ℝ)*10000^15)
  let C : ℝ := Real.exp 1*(3300*W^11)/2
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (show 0<340*v by positivity)).comp hCast).eventually_ge_atTop C
  have hCut := ((tendsto_rpow_atTop (show 0<lateDegreeThinEta by norm_num [lateDegreeThinEta])).comp hCast).eventually_ge_atTop (((r:ℝ)+4)/2)
  filter_upwards [hGrow,hCut,eventually_ge_atTop (12:ℕ)] with n hGrow hCut hn
  intro i hi X P K h
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hX : 1≤X := Real.one_le_rpow hn1 hv.le
  obtain ⟨hK,hK2,h60000,hQK,hCK,hF2,h2212,h2200,h8⟩ := thin_late_raw_coefficients r X hX
  have hScale : (n:ℝ)^(2*lateDegreeThinEta)≤h :=
    (wheel_integerCut_corridor hn (show 0≤lateDegreeThinEta by norm_num [lateDegreeThinEta])
      (show lateDegreeThinEta≤1/2 by norm_num [lateDegreeThinEta]) i hi).2.2.1
  have hh : 0≤h := (Real.rpow_nonneg hn0.le _).trans hScale
  have hs : (n:ℝ)^lateDegreeThinEta≤√h := by
    apply (Real.le_sqrt (Real.rpow_nonneg hn0.le _) hh).mpr
    rw [←Real.rpow_mul_natCast hn0.le,show lateDegreeThinEta*(2:ℕ)=2*lateDegreeThinEta by push_cast; ring]
    exact hScale
  have hs' : (r:ℝ)+4≤2*√h := by
    have h := (show ((r:ℝ)+4)/2≤(n:ℝ)^lateDegreeThinEta from hCut).trans hs
    linarith only [h]
  have hEq : K=W*X^60 := by
    unfold K nativeLateRawKnob W
    rw [(native_third_scaled_exponents 10000 X 4).2]
    change _*2*(_*X^60)=_
    ring
  refine ⟨hK,hK2,hs',h60000,hQK,hCK,hF2,h2212,h2200,h8,?_⟩
  rw [hEq]
  calc
    _=C*X^660 := by unfold C; ring
    _≤(n:ℝ)^(340*v)*X^660 := mul_le_mul_of_nonneg_right hGrow (pow_nonneg (zero_le_one.trans hX) _)
    _=(n:ℝ)^(1000*v) := by
      unfold X
      rw [←Real.rpow_mul_natCast hn0.le,←Real.rpow_add hn0]
      congr 1
      push_cast
      ring

#print axioms thin_actual_late_raw_knobs

set_option maxHeartbeats 1000000 in
theorem degree_gate_thin_actual_moving_data {v : ℝ} (hv : 0<v)
    (hvε : v≤lateDegreeThinGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateThinStrongPrefix N r i g→
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      ∃ M, DegreeGateActualMovingData g T hw M (sharedBFLD N i) ((N:ℝ)^v) (thinDegreeMovingStripe N i) := by
  filter_upwards [degree_gate_portable_actual_prefix_semigroup (a:=lateDegreeThinA) (η:=lateDegreeThinEta)
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM]) hv
    (by norm_num [lateDegreeThinEta]) (by norm_num [lateDegreeThinEta])
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM,lateDegreeThinEta]) lateDegreeThinJ
    (by norm_num) (by norm_num [lateDegreeThinEta]),degree_gate_thin_moving_actual_baseline hv,
    thin_moving_stripe_jet_feasible v hv hvε,eventually_ge_atTop (12:ℕ)] with N hSem hBase hFeas hN
  intro r i g hg T hw
  let X := (N:ℝ)^v
  let h := sharedBFLD N i
  let ζ := thinDegreeMovingStripe N i
  let R := degreeGateNormHorizon h
  let C := physicalCatalog g T hw
  have hi : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N := hg.1.1.1
  have hD : sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]; rfl
  obtain ⟨_,_,⟨e₀,he₀⟩,_⟩ := t4_arbitrary_cut_good_rows (by norm_num [lateDegreeThinEta]) (by norm_num [lateDegreeThinEta])
    N hN lateDegreeThinA i g hi hg.1.1.2.1 hg.1.1.2.2
  let e : CutEdge g := ⟨e₀,he₀⟩
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hx : 1≤X := Real.one_le_rpow hn1 hv.le
  have hP := thin_moving_stripe_pointwise N hN i hi
  obtain ⟨hh,_,hinv,hxinv,_⟩ := hP
  have hh0 : 0<h := zero_lt_one.trans_le hh
  -- Normalize the actual eligible-triangle counts before constructing the tape limit.
  obtain ⟨_,_,_,_,hζ1,hRX,hAbs,hBall,_⟩ := hFeas i hi
  have hζL : 1/h≤ζ := hinv.trans hxinv
  have hRows (j : CutEdge g) : |((C.offers j).card:ℝ)/h-1|≤ζ ∧ ((C.offers j).card:ℝ)≤2*h := by
    have H := degree_gate_thin_moving_live_rows N r i g hg j
    rw [←hD,←degree_gate_physical_offers_card_exact g T hw j] at H
    change |((C.offers j).card:ℝ)-h|≤ζ*h at H
    have H' := div_le_div_of_nonneg_right H hh0.le
    rw [mul_div_cancel_right₀ _ hh0.ne'] at H'
    refine ⟨?_,?_⟩
    · have hE : ((C.offers j).card:ℝ)/h-1=(((C.offers j).card:ℝ)-h)/h := by rw [sub_div,div_self hh0.ne']
      rwa [hE,abs_div,abs_of_pos hh0]
    · nlinarith only [(abs_le.mp H).2,mul_le_mul_of_nonneg_right hζ1 hh0.le]
  choose M hM using (fun τ : CutFace T=>degree_gate_parameter_vector_limit C τ)
  refine ⟨M,⟨hM,?_,hRows,?_⟩⟩
  · intro s hs
    unfold degreeGatePhysicalC
    rw [degree_gate_physical_gate_transition,hD]
    simpa only [←hD] using hSem i hi g hg.1.1 (by exact hg.1.2.2) e s (by simpa only [←hD] using hs)
  · intro S hS s hs b hb τ
    have hE := hBase r i g hg X ζ hx (by simpa only [←hD] using hRX) le_rfl hζ1 le_rfl
      (by simpa only [←hD] using hζL) hBall τ (M τ) (hM τ) S hS.1
      (by simpa only [←hD] using hS.2) b hb
    rw [←hD] at hE
    refine ⟨fun e=>Real.exp_le_exp.mpr ((le_abs_self _).trans ((hE.1 s hs e).trans ?_)),?_⟩
    · nlinarith only [hAbs,show 0≤X^3*ζ by have := zero_le_one.trans hx; have := (one_div_pos.mpr hh0).le.trans hζL; positivity]
    · intro e q hq
      have H := hE.2 s hs e q hq
      exact ⟨H.1.2.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRX (by norm_num)) hh0.le),
        H.1.2.2,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2⟩

#print axioms degree_gate_thin_actual_moving_data
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
