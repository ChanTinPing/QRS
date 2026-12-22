module

public import TrueFourCycleSameMOrdinaryJumpNumbers
public import TrueFourCycleSameMOrdinaryRankBridge
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalNoiseRate
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTrueScale
@[expose] public section

/-! Source-only true pre-state rates. The target strip is from the same
accepted graph: pre-state live support, degree, and all-pair codegree.
No application of a good-state theorem to the post-removal graph. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
theorem eventually_ordinary_actual_jump_and_taylor {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r i : ℕ,∀ G,degreeGateStrongPrefix n r a i G →
      ∀ (base : Offer) (q₀ : ℝ),0≤q₀ → q₀*√(n:ℝ)≤4 →
      ∀ t∈liveProposals (physicalCompleteOffers n) G,
        let h := sharedBFLD n i
        let P := (n:ℝ)^(16*v)
        |ordinaryPrivateC4 n base q₀ (removeOffer G t)-ordinaryPrivateC4 n base q₀ G-
          ordinaryPrivateLinearJump n base q₀ G t|≤384*P^4/h ∧
        |ordinaryPrivateC4 n base q₀ (removeOffer G t)-ordinaryPrivateC4 n base q₀ G|≤
          2048*P^4*√(n:ℝ)/√h := by
  filter_upwards [degree_gate_actual_prefix_noise_rate_from_stripe ha hv ha' hv',
    degree_gate_true_prefix_scale ha,prefix_root_pay_uniform_of_native_guard ha ha' hv hv',
    native_moving_stripe_jet_feasible v hv hv',eventually_ge_atTop (12:ℕ)]
    with n hJump hScale hRoot hFeas hn
  intro r i G hg base q₀ hq hq' t ht h P
  let x := √(n:ℝ)
  let k := √h
  let p := sharedBFLp n i
  let m := ordinaryPrivateFieldJump n base G t
  let W : Fin n → Fin n → ℝ := prefixAdjacency G
  let α := 3*P/k
  let S (u w : Fin n) := α*W u w+q₀
  have hIndex := hg.1.1.1.1
  have hn1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<(n:ℝ) := by linarith
  have hp : 0<p := native_degree_grid_p_pos hn hIndex
  have hh : 1≤h := (hFeas i hIndex).1
  have hx : 1≤x := (Real.le_sqrt (by norm_num) hn0.le).2 (by simpa only [one_pow] using hn1)
  have hk : 1≤k := (Real.le_sqrt (by norm_num) (zero_le_one.trans hh)).2
    (by simpa only [one_pow] using hh)
  have hx2 : x^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hk2 : k^2=h := Real.sq_sqrt (zero_le_one.trans hh)
  have hkPos : 0<k := zero_lt_one.trans_le hk
  have hkEq : k=x*p := by
    change √((n:ℝ)*p^2)=x*p
    rw [Real.sqrt_mul hn0.le,Real.sqrt_sq hp.le]
  have hP1 : 1≤P := Real.one_le_rpow hn1 (by positivity)
  have hα : 0≤α := by unfold α; positivity
  obtain ⟨_,_,hLabels⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hN := hJump r i G hg base t ht
  change (∑ e∈G.toFinset,
    |degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) (removeOffer G t)-
      degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) G|)≤k⁻¹*P at hN
  have hMass : ordinaryEdgeMass (fun i j=>|m i j|)≤2*P/k := by
    change ordinaryEdgeMass (fun i j=>|ordinaryPrivateFieldJump n base G t i j|)≤2*P/k
    rw [ordinary_ordered_field_jump_mass n G hLabels base t]
    exact (mul_le_mul_of_nonneg_left hN (by norm_num)).trans_eq (by ring)
  have hOld (u w : Fin n) (hu : u≠w) (he : canonicalEdge u.val w.val∈G) :
      |nativePrefixGradientField n G base u w|≤2/k := by
    let B := degreeGateModelQ h 1
    let Y := (n:ℝ)^v
    let ζ := nativeDegreeMovingStripe n i
    have H := hRoot r i G hg base (canonicalEdge u.val w.val) (List.mem_toFinset.mpr he)
    change |degreeGatePhysicalRootPay clockMeasure (canonicalEdge u.val w.val).1
      (canonicalEdge u.val w.val).2 base (physicalCompleteOffers n) G-B|≤B*(1000*Y^3*ζ) at H
    have hSmall : 1000*Y^3*ζ≤1 := by
      have H' : 2200*Y^3*ζ≤1 := (hFeas i hIndex).2.2.2.2.2.2.1
      have Hζ : 0≤ζ := (by positivity : 0≤1/k).trans (hFeas i hIndex).2.2.2.1
      have hY : 0≤Y^3*ζ := mul_nonneg (pow_nonneg (Real.rpow_nonneg hn0.le v) 3) Hζ
      linarith only [H',hY]
    have hB : 0≤B := Real.exp_nonneg _
    have hB' : B≤k⁻¹ := degree_gate_model_q_le_inverse_sqrt (zero_lt_one.trans_le hh)
    unfold nativePrefixGradientField
    rw [ite_eq_right hu]
    let C := degreeGatePhysicalRootPay clockMeasure (canonicalEdge u.val w.val).1
      (canonicalEdge u.val w.val).2 base (physicalCompleteOffers n) G
    change |C| ≤ 2/k
    calc
      |C| = |(C-B)+B| := congrArg abs (sub_add_cancel C B).symm
      _ ≤ |C-B|+B := by simpa only [abs_of_nonneg hB] using abs_add_le (C-B) B
      _ ≤ B*(1000*Y^3*ζ)+B := add_le_add_left H _
      _ ≤ B*1+B := add_le_add_left (mul_le_mul_of_nonneg_left hSmall hB) _
      _ = 2*B := by ring
      _ ≤ 2*k⁻¹ := mul_le_mul_of_nonneg_left hB' (by norm_num)
      _ = 2/k := by ring
  have hNew (u w : Fin n) (hu : u≠w) (he : canonicalEdge u.val w.val∈G) :
      |nativePrefixGradientField n (removeOffer G t) base u w|≤α := by
    let e := canonicalEdge u.val w.val
    let f (z : Edge) :=
      |degreeGatePhysicalRootPay clockMeasure z.1 z.2 base (physicalCompleteOffers n) (removeOffer G t)-
        degreeGatePhysicalRootPay clockMeasure z.1 z.2 base (physicalCompleteOffers n) G|
    have hPnt : f e≤∑ z∈G.toFinset,f z :=
      single_le_sum (fun z _=>abs_nonneg _) (List.mem_toFinset.mpr he)
    have hΔ : |m u w|≤k⁻¹*P := by
      simpa only [m,ordinaryPrivateFieldJump,nativePrefixGradientField,ite_eq_right hu,e,f] using hPnt.trans hN
    have H : |nativePrefixGradientField n (removeOffer G t) base u w|≤
        |m u w|+|nativePrefixGradientField n G base u w| := by
      unfold m ordinaryPrivateFieldJump
      convert abs_add_le (_-nativePrefixGradientField n G base u w) (nativePrefixGradientField n G base u w) using 1
      ring
    have hRate : k⁻¹*P+2/k≤α := by
      unfold α
      have hEq : k⁻¹*P=P/k := by ring
      rw [hEq,←add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hP1]) hkPos.le
    exact H.trans ((add_le_add hΔ (hOld u w hu he)).trans hRate)
  have hBefore (u w : Fin n) : |signedCenter (nativePrefixGradientField n G base) q₀ u w|≤S u w := by
    by_cases hEq : u=w
    · subst w
      simp [signedCenter,nativePrefixGradientField,S,W,prefixAdjacency,hq]
    · by_cases he : canonicalEdge u.val w.val∈G
      · have H := hOld u w hEq he
        have hScale' : 2/k≤α := (div_le_div_of_nonneg_right (by linarith only [hP1]) hkPos.le)
        have hL : u≠w ∧ canonicalEdge u.val w.val∈G := ⟨hEq,he⟩
        simp only [S,W,prefixAdjacency,ite_eq_left hL,mul_one,signedCenter,ite_eq_right hEq,sub_zero]
        exact (abs_sub _ _).trans (add_le_add (H.trans hScale') (by rw [abs_of_nonneg hq]))
      · simp [signedCenter,S,W,prefixAdjacency,hEq,he,ordinary_native_private_vanish n base G u w he,abs_of_nonneg hq]
  have hAfter (u w : Fin n) : |signedCenter (nativePrefixGradientField n (removeOffer G t) base) q₀ u w|≤S u w := by
    by_cases hEq : u=w
    · subst w
      simp [signedCenter,nativePrefixGradientField,S,W,prefixAdjacency,hq]
    · by_cases he : canonicalEdge u.val w.val∈G
      · have hL : u≠w ∧ canonicalEdge u.val w.val∈G := ⟨hEq,he⟩
        simp only [S,W,prefixAdjacency,ite_eq_left hL,mul_one,signedCenter,ite_eq_right hEq,sub_zero]
        exact (abs_sub _ _).trans (add_le_add (hNew u w hEq he) (by rw [abs_of_nonneg hq]))
      · have he' : canonicalEdge u.val w.val∉removeOffer G t := fun h=>he (mem_of_mem_remove h)
        simp [signedCenter,S,W,prefixAdjacency,hEq,he,ordinary_native_private_vanish n base _ u w he',abs_of_nonneg hq]
  have hRow (u : Fin n) : ∑ w,W u w≤3*x*k := by
    have H : ∑ w,W u w = ((degreeGateVertexInventory G.toFinset u.val).card:ℝ) := by
      have hd := ordinary_vertex_edge_row_sum n G hLabels (fun _ : Edge=>(1:ℝ)) u
      simpa [W,prefixAdjacency] using hd
    have hpEq : degreeAuxMass n i/degreeAuxMass n 0=p := by
      unfold p sharedBFLp bflNoiseDensity degreeAuxMass
      simp
    calc
      _ = ((degreeGateVertexInventory G.toFinset u.val).card:ℝ) := H
      _ ≤ 3*(n:ℝ)*p := hpEq ▸ (hScale r i G hg).2.2.2 u
      _ = 3*x*k := by rw [hkEq,←hx2]; ring
  have hCode (u w : Fin n) (hI : u≠w) : ∑ z,W u z*W z w≤2*k^2 := by
    change signedSquare (prefixAdjacency G) u w≤_
    rw [prefixAdjacency_square G hI,hk2]
    let ζ := nativeDegreeMovingStripe n i
    have H : |((allPairWedges (physicalCompleteOffers n) G (canonicalEdge u.val w.val)).card:ℝ)-h|≤ζ*h :=
      le_of_not_gt (fun hBad=>hg.2 (Or.inl ⟨u,w,hI,hBad⟩))
    have hζ : ζ≤1 := (hFeas i hIndex).2.2.2.2.1
    linarith only [(abs_le.mp H).2,mul_le_mul_of_nonneg_right hζ (zero_le_one.trans hh)]
  have hW (u w : Fin n) : 0≤W u w ∧ W u w≤1 := by
    unfold W prefixAdjacency
    split <;> norm_num
  obtain ⟨bRow,bOff,bPair⟩ := ordinary_supported_envelope_rows W α q₀ (3*x*k) (2*k^2)
    hα hq hW (prefixAdjacency_symm G) hRow hCode
  obtain ⟨nRow,nOff,nPair⟩ := ordinary_prestate_box_numbers x k P q₀ hx hk hP1 hq hq'
  let R := 13*P*x
  let K := 128*P^2
  have hK : 0≤K := by unfold K; positivity
  have fRow (u : Fin n) : ∑ w,S u w≤R := by
    exact (bRow u).trans (by simpa only [Fintype.card_fin,hx2] using nRow)
  have fOff (u w : Fin n) (hw : u≠w) : ∑ z,S u z*S z w≤K := by
    exact (bOff u w hw).trans (by simpa only [Fintype.card_fin,hx2] using nOff)
  have fPair (u w j l : Fin n) : S w j*S l u≤K := (bPair u w j l).trans nPair
  have hM0 : 0≤ordinaryEdgeMass (fun i j=>|m i j|) := sum_nonneg fun i _=>sum_nonneg fun j _=>abs_nonneg _
  obtain ⟨sT,sM⟩ := ordinary_prestate_jump_numbers x k P (ordinaryEdgeMass (fun i j=>|m i j|))
    hx hk hP1 hM0 hMass
  rw [hk2] at sT
  refine ⟨(ordinary_private_fixed_center_Taylor n base q₀ G t S hBefore hAfter K hK
    (fun u w hw=>fOff w u hw.symm) fPair).trans sT,?_⟩
  let A := signedCenter (nativePrefixGradientField n G base) q₀
  let B := signedCenter (nativePrefixGradientField n (removeOffer G t) base) q₀
  have hΔ (i j : Fin n) : B i j-A i j=m i j := ordinary_native_private_jump_center n base q₀ G t i j
  have hD (i : Fin n) : B i i-A i i=0 := by
    rw [hΔ]
    simp [m,ordinaryPrivateFieldJump,nativePrefixGradientField]
  have hBS : ∀ i j,B i j=B j i := ordinary_centered_private_symm n base q₀ (removeOffer G t)
  have hAS : ∀ i j,A i j=A j i := ordinary_centered_private_symm n base q₀ G
  have hSym (i j : Fin n) : B i j-A i j=B j i-A j i := by rw [hBS i j,hAS i j]
  have H := ordinary_distinct_c4_jump_budget A B S hBefore hAfter hD hSym R K
    (by unfold R; positivity) hK fRow fOff fPair
  dsimp only at H
  simp only [hΔ] at H
  exact H.trans sM

#print axioms eventually_ordinary_actual_jump_and_taylor
end
end JSP960.TrueFourCycle
