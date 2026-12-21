module

public import TrueFourCycleIndependentOffFreshEndpointErrorNumeric
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Matrix Topology
noncomputable section

/-- Same actual accepted cut, a fixed k and all admissible longer
endpoint paths simultaneously. The positive slack v dominates any
chosen polylogarithmic depth (and its finite constants). -/
theorem off_fresh_deep_native_relative_fixed_horizon (v : ℝ) (hv : 0<v)
    (hSmallV : v+1/(offDeepM:ℝ)-offDeepGamma-offDeepEta<0) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
      let h := sharedBFLD N i
      let δ := offFreshDeepMovingStripe N i
      ∀ (u : GraphVertex G) (x y : effectivePhysicalSpoke G u) (R m : ℕ)
        (F : Finset (effectivePhysicalSpoke G u)),
        let D := (Fintype.card (effectivePhysicalSpoke G u):ℝ)
        (R:ℝ)≤(N:ℝ)^v → F.card≤R+2 → 2*(k+1) ≤ m → m≤R →
        |((offFreshSimpleEndpointRoster (offFreshSpokePhysicalLink G u) m x y F).card:ℝ)
          -h^m/D|≤((N:ℝ)^(3*v)*δ)*(h^m/D) := by
  obtain ⟨k,hk⟩ := off_fresh_deep_choose_fixed_mixing_power
  let C := offFreshEndpointCountConst k
  let w := bflSignedWeight offDeepM 1 0
  let α := 1/(offDeepM:ℝ)-offDeepGamma-offDeepEta
  have hVα : v+α<0 := by dsimp [α]; linarith only [hSmallV]
  have hAbs := eventual_const_rpow_absorption (c:=3*C*w) (a:=v+α) (b:=(v+α)/2)
    (by
      apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      rw [mul_two]
      exact add_lt_of_neg_right _ hVα)
  have hAbs' := eventual_const_rpow_absorption (c:=9*C) (a:=2*v) (b:=3*v) (by linarith only [hv])
  have hLim := (tendsto_rpow_neg_atTop (neg_pos.mpr (div_neg_of_neg_of_pos hVα (by norm_num : (0:ℝ)<2)))).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)
  rw [neg_neg] at hLim
  have hHalf := hLim.eventually_le_const (show 0<(1/2:ℝ) by norm_num)
  refine ⟨k,?_⟩
  filter_upwards [hk,off_fresh_deep_native_endpoint_relative,hAbs,hAbs',hHalf,
    eventually_ge_atTop (12:ℕ)] with N hMixN hActual hAbsN hAbsN' hHalfN hN
  intro i G hG h δ u x y R m F D hR hF hLen hmR
  let q := (N:ℝ)^(-offDeepA)+(N:ℝ)^(-(offDeepA/(8*((2^(offDeepJ+1):ℕ):ℝ))))
  have hi : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut offDeepEta N := hG.1.2.1
  obtain ⟨hh1,hhN,hInv,hLow,_,hUp⟩ := off_fresh_deep_stripe_pointwise N hN i hi
  have hInvδ : 1/h≤δ := hInv.trans hLow
  have hh : 0<h := zero_lt_one.trans_le hh1
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hδ0 : 0≤δ := (by positivity : (0:ℝ)≤1/h).trans hInvδ
  have hC0 : 0≤C := by unfold C offFreshEndpointCountConst; positivity
  have hC1 : 1≤C := by
    unfold C offFreshEndpointCountConst
    have h : 0≤2*(k:ℝ)*3^k := by positivity
    linarith only [h]
  have hG0 := complete_accepted_geometry hG.1.1.2.1
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hG0.2.2 e (List.mem_toFinset.mp he)).1
  have hBounds (e : Edge) (he : e∈G.toFinset) : e.2<N := (hG0.2.2 e (List.mem_toFinset.mp he)).2
  have hDN : D≤N := by
    change (Fintype.card (effectivePhysicalSpoke G u):ℝ)≤N
    exact_mod_cast off_fresh_spoke_degree_le_complete_vertex_count N G u hSort hBounds
  have hMix : D*q^(k+1)≤δ := by
    refine (mul_le_mul_of_nonneg_right hDN (by unfold q; positivity)).trans ?_
    refine (show (N:ℝ)*q^(k+1)≤(N:ℝ)^(-1:ℝ) from hMixN).trans ?_
    rw [Real.rpow_neg_one]
    exact (inv_le_inv₀ hN0 hh).2 hhN |>.trans (by simpa only [one_div] using hInvδ)
  have hV : (1:ℝ)≤(N:ℝ)^v := Real.one_le_rpow hN1 hv.le
  have hR3 : (R:ℝ)+2≤3*(N:ℝ)^v := by linarith only [hR,hV]
  have hSmall : C*((R:ℝ)+2)*δ≤1/2 := by
    have hUp' : δ≤w*(N:ℝ)^α := hUp
    calc
      _ ≤ (C*(3*(N:ℝ)^v))*(w*(N:ℝ)^α) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR3 hC0) hUp' hδ0 (by positivity)
      _ = (3*C*w)*(N:ℝ)^(v+α) := by rw [Real.rpow_add hN0]; ring
      _ ≤ (N:ℝ)^((v+α)/2) := hAbsN
      _ ≤ _ := hHalfN
  have hδ1 : δ≤1 := by
    have hLo : δ≤C*((R:ℝ)+2)*δ := by
      have hC2 : 1≤C*((R:ℝ)+2) := by nlinarith only [hC1,mul_nonneg hC0 (Nat.cast_nonneg (α:=ℝ) R)]
      exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC2 hδ0)
    exact (hLo.trans hSmall).trans (by norm_num)
  obtain ⟨hSmallRow,hE,hDelta,hNum⟩ :=
    off_fresh_native_endpoint_error_numeric h D q δ k R m F.card hh hδ0 hF hmR hInvδ hMix hSmall
  have hP := hActual i G hG u x y R k m F hδ0 hδ1 hSmallRow hE hDelta hLen hmR
  have hBudget : C*((R:ℝ)+2)^2≤(N:ℝ)^(3*v) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR3 2) hC0).trans ?_
    have hPower : ((N:ℝ)^v)^2=(N:ℝ)^(2*v) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]
      norm_num [mul_comm]
    rw [mul_pow,hPower,←mul_assoc,show C*(3:ℝ)^2=9*C by ring]
    exact hAbsN'
  exact hP.trans (mul_le_mul_of_nonneg_right
    (hNum.trans (mul_le_mul_of_nonneg_right hBudget hδ0)) (by positivity))

#print axioms off_fresh_deep_native_relative_fixed_horizon
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
