module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalNoiseRate
public import TerminalDegreeLateEnergyThinPredictorBaseline
public import TerminalDegreeLateEnergyThinPredictorGrid
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

def thinDegreeMovingStripe (n i : ℕ) : ℝ :=
  bflSignedWeight lateDegreeThinM 1 0 * sharedBFLζ n lateDegreeThinM lateDegreeThinGamma i

theorem thin_moving_stripe_pointwise (n : ℕ) (hn : 12≤n) (i : ℕ) (hi : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n) :
    let x := (n:ℝ)
    let h := sharedBFLD n i
    let δ := thinDegreeMovingStripe n i
    let w := bflSignedWeight lateDegreeThinM 1 0
    1≤h ∧ h≤x ∧ 1/h≤1/√h ∧ 1/√h≤δ ∧ δ≤w*x^(-lateDegreeThinGamma) := by
  intro x h δ w
  have hx1 : 1≤x := by unfold x; exact_mod_cast (show 1≤n by omega)
  have hx : 0<x := zero_lt_one.trans_le hx1
  have hC := wheel_integerCut_corridor hn (show 0≤lateDegreeThinEta by norm_num [lateDegreeThinEta])
    (show lateDegreeThinEta≤1/2 by norm_num [lateDegreeThinEta]) i hi
  have hLo : x^(2*lateDegreeThinEta)≤h := hC.2.2.1
  have hHi : h≤x := hC.2.2.2
  have hL : 1≤h := (Real.one_le_rpow hx1 (by norm_num [lateDegreeThinEta])).trans hLo
  have hh : 0<h := zero_lt_one.trans_le hL
  have hS0 : 0<√h := Real.sqrt_pos.mpr hh
  have hSelf : √h≤h := (Real.sqrt_le_iff).mpr ⟨hh.le,by nlinarith only [hL,sq_nonneg (h-1)]⟩
  have h1 : 1/h≤1/√h := div_le_div_of_nonneg_left (by norm_num) hS0 hSelf
  let κ := 1/(lateDegreeThinM:ℝ)-lateDegreeThinGamma
  have hw : 1≤w := by unfold w bflSignedWeight; exact one_le_pow₀ (by norm_num : (1:ℝ)≤3)
  have hκ : 0≤κ := by norm_num [κ,lateDegreeThinM,lateDegreeThinGamma]
  have hA : 1≤w*x^κ := by
    have hi1 := Real.one_le_rpow hx1 hκ
    simpa only [one_mul] using mul_le_mul hw hi1 (by norm_num : (0:ℝ)≤1) (zero_le_one.trans hw)
  have hδ : δ=w*(x^κ/√h) := by
    unfold δ thinDegreeMovingStripe
    rw [degree_gate_moving_stripe_factor n lateDegreeThinM i lateDegreeThinGamma (by omega)
      (thin_degree_grid_p_pos hn hi)]
  rw [←mul_div_assoc] at hδ
  have hS : x^lateDegreeThinEta≤√h := by
    apply (Real.le_sqrt (Real.rpow_nonneg hx.le _) hh.le).mpr
    rw [←Real.rpow_mul_natCast hx.le,show lateDegreeThinEta*(2:ℕ)=2*lateDegreeThinEta by push_cast; ring]
    exact hLo
  have hδL : 1/√h≤δ := by rw [hδ]; exact div_le_div_of_nonneg_right hA hS0.le
  have hδU : δ≤w*x^(-lateDegreeThinGamma) := by
    rw [hδ]
    refine (div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hw) (Real.rpow_nonneg hx.le _))
      (Real.rpow_pos_of_pos hx _) hS).trans_eq ?_
    rw [mul_div_assoc,←Real.rpow_sub hx,show κ-lateDegreeThinEta= -lateDegreeThinGamma by
      norm_num [κ,lateDegreeThinEta,lateDegreeThinM,lateDegreeThinGamma]]
  exact ⟨hL,hHi,h1,hδL,hδU⟩

set_option maxHeartbeats 4100000 in
theorem thin_moving_stripe_uniform_small (v c ε : ℝ) (K : ℕ) (hc : 0≤c) (hε : 0<ε)
    (hK : v*(K:ℝ)<lateDegreeThinGamma) :
    ∀ᶠ n : ℕ in atTop,∀ i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let δ := thinDegreeMovingStripe n i
      c*X^K*(δ+1/√h)≤ε := by
  let w := bflSignedWeight lateDegreeThinM 1 0
  let β := lateDegreeThinGamma-v*(K:ℝ)
  have hβ : 0<β := sub_pos.mpr hK
  have hcast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLimit := ((tendsto_rpow_neg_atTop hβ).comp hcast).const_mul (2*c*w)
  rw [mul_zero] at hLimit
  filter_upwards [hLimit.eventually (eventually_le_nhds hε),eventually_ge_atTop (12:ℕ)] with n hEvt hn
  intro i hi X h δ
  let x := (n:ℝ)
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<n by omega)
  have hX : 0≤X := Real.rpow_nonneg hx.le _
  obtain ⟨_,_,_,hδL,hδU⟩ := thin_moving_stripe_pointwise n hn i hi
  have hb : δ+1/√h≤2*(w*x^(-lateDegreeThinGamma)) := by
    have hu : δ≤w*x^(-lateDegreeThinGamma) := hδU
    have hl : 1/√h≤δ := hδL
    linarith only [hu,hl]
  have hEq : c*X^K*(2*(w*x^(-lateDegreeThinGamma)))=(2*c*w)*x^(-β) := by
    unfold X
    rw [←Real.rpow_mul_natCast hx.le,show -β=v*(K:ℝ)+(-lateDegreeThinGamma) by unfold β; ring,
      Real.rpow_add hx]
    ring
  have h := (mul_le_mul_of_nonneg_left hb (mul_nonneg hc (pow_nonneg hX _))).trans_eq hEq
  exact h.trans hEvt

set_option maxHeartbeats 4200000 in
theorem thin_moving_stripe_jet_feasible (v : ℝ) (hv : 0<v) (hκ : v≤lateDegreeThinGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let δ := thinDegreeMovingStripe n i
      1≤h ∧ 1≤X ∧ 1/h≤δ ∧ 1/√h≤δ ∧ δ≤1 ∧ degreeGateNormHorizon h≤X ∧
      2200*X^3*δ≤1 ∧ 3200*X^2*(1000*X^3*δ)≤1 ∧ 6*X^2*δ+177*X^5/h≤1/2 := by
  have hΓ : 0<lateDegreeThinGamma := by norm_num [lateDegreeThinGamma,lateDegreeThinM]
  have hv5 : v*(5:ℕ)<lateDegreeThinGamma := by push_cast; linarith only [hκ,hΓ]
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop hv).bound (show 0<(1:ℝ) by norm_num))
  filter_upwards [thin_moving_stripe_uniform_small v 3200000 1 5 (by norm_num) (by norm_num) hv5,
    hs,eventually_ge_atTop (12:ℕ)] with n hSmall hLog hn
  intro i hi X h δ
  let x := (n:ℝ)
  have hx12 : 12≤x := by unfold x; exact_mod_cast hn
  have hx1 : 1≤x := by linarith only [hx12]
  have hx0 : 0<x := by linarith only [hx12]
  have hX1 : 1≤X := Real.one_le_rpow hx1 hv.le
  have hX0 : 0<X := zero_lt_one.trans_le hX1
  obtain ⟨hh,hHi,hInv,hSqrt,_⟩ := thin_moving_stripe_pointwise n hn i hi
  have hh' : 1≤h := hh
  have hX2 : (1:ℝ)≤X^2 := one_le_pow₀ hX1
  have hX3 : (1:ℝ)≤X^3 := one_le_pow₀ hX1
  have hX5 : (1:ℝ)≤X^5 := one_le_pow₀ hX1
  have hδ0 : 0≤δ := (show (0:ℝ)≤1/√h by positivity).trans hSqrt
  have hB := hSmall i hi
  change 3200000*X^5*(δ+1/√h)≤1 at hB
  have hB' : 3200000*X^5*δ≤1 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (show (0:ℝ)≤1/√h by positivity)) (by positivity)).trans hB
  have hS : degreeGateNormHorizon h≤X := by
    have hL : degreeGateNormHorizon h≤Real.log x :=
      normalizedFinalTime_le_log (by linarith only [hx12]) (zero_lt_one.trans_le hh') hHi
    change ‖Real.log x‖≤1*‖X‖ at hLog
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx1),Real.norm_eq_abs,
      abs_of_pos hX0,one_mul] at hLog
    exact hL.trans hLog
  have hCoef : 1≤3200000*X^5 := by linarith only [hX5]
  have hd1 : δ≤1 := (show δ≤3200000*X^5*δ from
    le_mul_of_one_le_left hδ0 hCoef).trans hB'
  have h32 : 3200*X^2*(1000*X^3*δ)≤1 := by
    convert hB' using 1
    ring
  have h3 : X^3≤X^5 := pow_le_pow_right₀ hX1 (by norm_num)
  have h2 : X^2≤X^5 := pow_le_pow_right₀ hX1 (by norm_num)
  have h22 : 2200*X^3*δ≤1 := by
    refine le_trans ?_ hB'
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) hδ0
  have hiδ : 1/h≤δ := hInv.trans hSqrt
  have h44 : 6*X^2*δ+177*X^5/h≤1/2 := by
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (show (0:ℝ)≤6 by norm_num)) hδ0
    have hB₂ := mul_le_mul_of_nonneg_left hiδ (show 0≤177*X^5 by positivity)
    rw [mul_one_div] at hB₂
    linarith only [hA,hB₂,hB',mul_nonneg (zero_le_one.trans hX5) hδ0]
  exact ⟨hh',hX1,hiδ,hSqrt,hd1,hS,h22,h32,h44⟩

#print axioms thin_moving_stripe_pointwise
#print axioms thin_moving_stripe_jet_feasible

private theorem thin_moving_noise_numeric (X R h δ : ℝ)
    (hX : 1≤X) (hR : 0≤R) (hRX : R≤X) (hh : 0<h) (hInv : 1/h≤δ)
    (hSmall : 10000000000000000*X^15*δ≤1/2) :
    let D := 2200*X^3*δ
    let P := 300*X^3
    P≤h ∧ X*R*(4*D+6/h+192*R/h)≤1/2 ∧ 6*P^2*D+177*P^5/h≤1/2 := by
  intro D P
  have hX0 : 0≤X := zero_le_one.trans hX
  have hδ : 0≤δ := (one_div_pos.mpr hh).le.trans hInv
  let Y := X^15*δ
  have hY : 0≤Y := mul_nonneg (pow_nonneg hX0 _) hδ
  have hU (k : ℕ) (hk : k≤15) : X^k*δ≤Y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX hk) hδ
  have hMul (k s : ℕ) (hk : k≤s) : X^k*δ≤X^s*δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX hk) hδ
  have hSmall' : 10000000000000000*Y≤1/2 := by unfold Y; linarith only [hSmall]
  have hP' : P/h≤1 := by
    have h := (mul_le_mul_of_nonneg_left hInv (show 0≤P by unfold P; positivity))
    rw [mul_one_div] at h
    have h' := mul_le_mul_of_nonneg_left (hU 3 (by norm_num)) (show (0:ℝ)≤300 by norm_num)
    unfold P at h ⊢
    nlinarith only [h,h',hSmall',hY]
  have hP : P≤h := by simpa only [one_mul] using (div_le_iff₀ hh).mp hP'
  have hD0 : 0≤D := by unfold D; positivity
  have h6 : 6/h≤6*(X^3*δ) := by
    rw [←mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (hInv.trans (by simpa only [pow_zero,one_mul] using hMul 0 3 (by norm_num))) (by norm_num)
  have h192 : 192*R/h≤192*(X^3*δ) := by
    rw [mul_div_assoc,←mul_one_div R h]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (mul_le_mul hRX hInv (one_div_pos.mpr hh).le hX0).trans
      (by simpa only [pow_one] using hMul 1 3 (by norm_num))
  have hInner : 4*D+6/h+192*R/h≤8998*(X^3*δ) := by unfold D; linarith only [h6,h192]
  have hOuter : X*R≤X^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hRX hX0
  have hLeft : X*R*(4*D+6/h+192*R/h)≤1/2 := by
    have hT := mul_le_mul hOuter hInner
      (add_nonneg (add_nonneg (by positivity) (by positivity)) (by positivity)) (sq_nonneg X)
    have hY' := mul_le_mul_of_nonneg_left (hU 5 (by norm_num)) (show (0:ℝ)≤8998 by norm_num)
    nlinarith only [hT,hY',hSmall',hY]
  have hL : 6*P^2*D≤1188000000*Y := by
    unfold P D
    calc
      _ = 1188000000*(X^9*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hU 9 (by norm_num)) (by norm_num)
  have hR' : 177*P^5/h≤430110000000000*Y := by
    have h := mul_le_mul_of_nonneg_left hInv (show (0:ℝ)≤177*P^5 by unfold P; positivity)
    rw [mul_one_div] at h
    exact h.trans_eq (by unfold P Y; ring)
  exact ⟨hP,hLeft,by linarith only [hL,hR',hSmall',hY]⟩

set_option maxHeartbeats 5200000 in
theorem thin_moving_stripe_noise_feasible (v : ℝ) (hv : 0<v) (hκ : v≤lateDegreeThinGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let R := degreeGateNormHorizon h
      let δ := thinDegreeMovingStripe n i
      let D := 2200*X^3*δ
      let P := 300*X^3
      P≤h ∧ X*R*(4*D+6/h+192*R/h)≤1/2 ∧ 6*P^2*D+177*P^5/h≤1/2 ∧
      Real.exp 1*(732*P^5+3)≤(n:ℝ)^(16*v) := by
  let C : ℝ := Real.exp 1*(732*300^5+3)
  have hΓ : 0<lateDegreeThinGamma := by norm_num [lateDegreeThinGamma,lateDegreeThinM]
  have h15 : v*(15:ℕ)<lateDegreeThinGamma := by push_cast; linarith only [hκ,hΓ]
  have hGrow := ((tendsto_rpow_atTop hv).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [thin_moving_stripe_jet_feasible v hv hκ,hGrow,
    thin_moving_stripe_uniform_small v 10000000000000000 (1/2) 15 (by norm_num) (by norm_num) h15,
    eventually_ge_atTop (12:ℕ)] with n hI hGrow hS hn
  intro i hi X h R δ D P
  obtain ⟨hh,hX,hiδ,_,_,hRX,_,_,_⟩ := hI i hi
  have hh' : 0<h := zero_lt_one.trans_le hh
  have hX0 : 0≤X := zero_le_one.trans hX
  have hR : 0≤R := (degree_gate_normal_horizon_pos h hh').le
  have hB := hS i hi
  change 10000000000000000*X^15*(δ+1/√h)≤1/2 at hB
  have hB' : 10000000000000000*X^15*δ≤1/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0≤1/√h by positivity))
      (by positivity)).trans hB
  obtain ⟨h1,h2,h3⟩ := thin_moving_noise_numeric X R h δ hX hR hRX hh' hiδ hB'
  refine ⟨h1,h2,h3,?_⟩
  have hX15 : 1≤X^15 := one_le_pow₀ hX
  have hE : Real.exp 1*(732*P^5+3)≤C*X^15 := by
    unfold C P
    have h := mul_le_mul_of_nonneg_left hX15 (show (0:ℝ)≤3 by norm_num)
    have h' : 732*(300*X^3)^5+3≤(732*300^5+3)*X^15 := by nlinarith only [h]
    exact (mul_le_mul_of_nonneg_left h' (Real.exp_nonneg 1)).trans_eq (by ring)
  have hCX : C≤X := hGrow
  have hx0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  refine hE.trans ((mul_le_mul_of_nonneg_right hCX (pow_nonneg hX0 _)).trans_eq ?_)
  unfold X
  rw [←Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0]
  congr 1
  push_cast
  ring

#print axioms thin_moving_stripe_noise_feasible

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
theorem degree_gate_thin_actual_prefix_noise_rate {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateThinStrongPrefix N r i g→
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let R := degreeGateNormHorizon h
    let δ := bflSignedWeight lateDegreeThinM 1 0*sharedBFLζ N lateDegreeThinM lateDegreeThinGamma i
    let X := (N:ℝ)^v
    let D := 2200*X^3*δ
    let P := 300*X^3
    let T := liveProposals (physicalCompleteOffers N) g
    1≤X→R≤X→δ≤1→1/h≤δ→3200*X^2*(1000*X^3*δ)≤1→
    P≤h→500*X^3*δ≤1→X*R*(4*D+6/h+192*R/h)≤1/2→
    6*P^2*D+177*P^5/h≤1/2→
    ∀ base : Offer,∀ t∈T,
      (∑ e∈g.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) (removeOffer g t)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) g|)
      ≤(√h)⁻¹*(Real.exp 1*(732*P^5+3)) := by
  filter_upwards [degree_gate_portable_actual_prefix_semigroup (a:=lateDegreeThinA) (η:=lateDegreeThinEta)
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM]) hv
    (by norm_num [lateDegreeThinEta]) (by norm_num [lateDegreeThinEta])
    (by norm_num [lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM,lateDegreeThinEta]) lateDegreeThinJ
    (by norm_num) (by norm_num [lateDegreeThinEta]),degree_gate_thin_moving_actual_baseline hv,
    eventually_ge_atTop (12:ℕ)] with N hSem hBase hN
  intro r i g hg h R δ X D P T hX hRX hδ hInv hBall hPh hExp hSmall hSmall' base t ht
  have hi : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N := hg.1.1.1
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hX3 : X≤X^3 := by simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤3 by norm_num)
  have hXP : X≤P := by change X≤300*X^3; nlinarith only [hX3,hX0.le]
  have hP1 : 1≤P := hX.trans hXP
  have hh1 : 1≤h := hP1.trans hPh
  have hh : 0<h := zero_lt_one.trans_le hh1
  have hδ0 : 0<δ := (one_div_pos.mpr hh).trans_le hInv
  have hD0 : 0≤D := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hX0.le 3)) hδ0.le
  let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
  let C := physicalCatalog g T hw
  have hTrue := complete_accepted_geometry hg.1.1.2.1
  have hCanon (e : Edge) (he : e∈g) : canonicalEdge e.1 e.2=e := by
    have he' := (hTrue.2.2 e he).1
    change (min e.1 e.2,max e.1 e.2)=e
    rw [min_eq_left he'.le,max_eq_right he'.le]
  let e₀ : CutEdge g := ⟨canonicalEdge t.a t.b, by
    apply List.mem_toFinset.mpr
    apply eligible_iff_edges.mp (hw t ht)
    change (min t.a t.b,max t.a t.b)∈t.edges
    rw [min_eq_left t.ab.le,max_eq_right t.ab.le]
    simp [Offer.edges]⟩
  have hOp (u : ℝ) (hu : u∈Set.Icc 0 R) : ‖exp ℝ ((-u) • degreeGatePhysicalC g T hw h)‖≤X := by
    unfold degreeGatePhysicalC
    rw [degree_gate_physical_gate_transition]
    exact hSem i hi g hg.1.1 (by exact hg.1.2.2) e₀ u hu
  have hCount (e : CutEdge g) : ((C.offers e).card:ℝ)≤2*h := by
    have hRow := degree_gate_thin_moving_live_rows N r i g hg e
    change |((edgeHitChoices T e.val).card:ℝ)-h|≤δ*h at hRow
    change (((physicalCatalog g T hw).offers e).card:ℝ)≤2*h
    rw [degree_gate_physical_offers_card_exact]
    have hUpper := (abs_le.mp hRow).2
    linarith only [hUpper,mul_le_mul_of_nonneg_right hδ hh.le]
  have hSmallS (S : ℝ) (hs : S∈Set.Ioo 0 R) : X*S*(4*D+6/h+192*S/h)≤1/2 := by
    have hXR : 0≤X*R := mul_nonneg hX0.le (hs.1.le.trans hs.2.le)
    have hXS := mul_le_mul_of_nonneg_left hs.2.le hX0.le
    have hBody : 4*D+6/h+192*S/h≤4*D+6/h+192*R/h :=
      add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le (by norm_num)) hh.le) _
    have hNon : 0≤4*D+6/h+192*S/h :=
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) hD0) (div_nonneg (by norm_num) hh.le))
        (div_nonneg (mul_nonneg (by norm_num) hs.1.le) hh.le)
    exact (mul_le_mul hXS hBody hNon hXR).trans hSmall
  have hLimit :=
    degree_gate_physical_noise_from_normalized_baseline (physicalCompleteOffers N) g
      hTrue.1 hCanon h X D hh1 hX hD0 hRX hSmall' hOp hCount
  refine hLimit ?_ ?_ base t ht
  · intro τ M hM S hs u hu b hb
    have hBox := hBase r i g hg X δ hX hRX le_rfl hδ le_rfl hInv hBall τ M hM S hs.1.le hs.2 b hb
    refine ⟨fun e=>Real.exp_le_exp.mpr ((le_abs_self _).trans ((hBox.1 u hu e).trans hExp)),?_⟩
    intro e q hq
    have hs' := hBox.2 u hu e q hq
    exact ⟨hs'.1.2.2,hs'.2.1,hs'.2.2.1,hs'.2.2.2.1⟩
  · intro τ M hM S hs u hu b hb e
    have hBox := hBase r i g hg X δ hX hRX le_rfl hδ le_rfl hInv hBall τ M hM S hs.1.le hs.2 b hb
    have hLog := degree_gate_one_physical_noise_first_log g T hw τ M hM b h S X D hb hh hs.1.le hs.2
      hX (hs.2.le.trans hRX) hD0 hPh (hSmallS S hs)
      (fun x hx=>hOp x ⟨hx.1,hx.2.trans hs.2.le⟩) hCount
      (fun x hx j q hq=>(hBox.2 x hx j q hq).1.2.2)
      (fun x hx j q hq=>⟨(hBox.2 x hx j q hq).2.1,(hBox.2 x hx j q hq).2.2.1,
        (hBox.2 x hx j q hq).2.2.2.1⟩)
    exact hLog u hu e

set_option maxHeartbeats 2000000 in
theorem degree_gate_thin_actual_prefix_noise_rate_from_stripe {v : ℝ}
    (hv : 0<v) (hvε : v≤lateDegreeThinGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateThinStrongPrefix N r i g→
    let h := sharedBFLD N i
    let T := liveProposals (physicalCompleteOffers N) g
    ∀ base : Offer,∀ t∈T,
      (∑ e∈g.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) (removeOffer g t)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) g|)
      ≤(√h)⁻¹*(N:ℝ)^(16*v) := by
  filter_upwards [degree_gate_thin_actual_prefix_noise_rate hv,
    thin_moving_stripe_jet_feasible v hv hvε,thin_moving_stripe_noise_feasible v hv hvε] with N hRate hFeas hNoise
  intro r i g hg h T base t ht
  have hi : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N := hg.1.1.1
  let X := (N:ℝ)^v
  let δ := thinDegreeMovingStripe N i
  have hEq : wheelCutDensity N (lowerCommonM₀ N) i=h := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨hh,hX,hInv,_,hδ,hR,hExp,hBall,_⟩ := hFeas i hi
  obtain ⟨hPh,hSmall,hJump,hBig⟩ := hNoise i hi
  have hδ0 : 0≤δ := (one_div_pos.mpr (zero_lt_one.trans_le (show 1≤h from hh))).le.trans hInv
  have hEXP : 500*X^3*δ≤1 := by
    have h₀ : 0≤X^3*δ := mul_nonneg (pow_nonneg (zero_le_one.trans (show 1≤X from hX)) _) hδ0
    have h₁ : 2200*X^3*δ≤1 := hExp
    nlinarith only [h₀,h₁]
  have hR' : degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i)≤X := by rw [hEq]; exact hR
  have hInv' : 1/wheelCutDensity N (lowerCommonM₀ N) i≤δ := by rw [hEq]; exact hInv
  have hPh' : 300*X^3≤wheelCutDensity N (lowerCommonM₀ N) i := by rw [hEq]; exact hPh
  have hSmall' : X*degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i)*
      (4*(2200*X^3*δ)+6/wheelCutDensity N (lowerCommonM₀ N) i+
        192*degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i)/wheelCutDensity N (lowerCommonM₀ N) i)≤1/2 := by
    rw [hEq]
    exact hSmall
  have hJump' : 6*(300*X^3)^2*(2200*X^3*δ)+177*(300*X^3)^5/wheelCutDensity N (lowerCommonM₀ N) i≤1/2 := by
    rw [hEq]
    exact hJump
  have hStep := hRate r i g hg hX hR' hδ hInv' hBall hPh' hEXP hSmall' hJump' base t ht
  rw [hEq] at hStep
  exact hStep.trans (mul_le_mul_of_nonneg_left hBig (inv_nonneg.mpr (Real.sqrt_nonneg h)))

#print axioms degree_gate_thin_actual_prefix_noise_rate_from_stripe

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
