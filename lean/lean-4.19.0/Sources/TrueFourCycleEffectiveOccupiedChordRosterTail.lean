module

public import TrueFourCycleEffectiveOccupiedChordRosterSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1600000 in
theorem effective_native_chord_roster_negligible {A a : ℝ}
    (hA : 0≤A) (ha : 0<a) (hΓ : a<canonicalBFLGamma)
    (B L : ℕ) (hB : (2*(B:ℝ)+1)*sharedCutEta<1/2)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, ((2*(R+3)+1:ℕ):ℝ)≤A*(Real.log (N:ℝ))^2 →
      let h := lowerCommonD N
      let C := h^B*(Real.log (N:ℝ))^L
      ∀ w : (r : ℕ)→Graph→effectiveWheelChordRoster N r→ℝ,
      (∀ r<R,∀ G x, |w r G x|≤C/h^(r+2)) →
      let pay := fun G=>∑ r∈range R,∑ x,hostSeedIndicator (effectiveWheelChordEdges x) G*|w r G x|
      prob (actualRankLaw (physicalCompleteOffers N)) (fun u=>
        decide (ε*(N:ℝ)*h<pay (t4ActualPrefixHost N u)))≤δ := by
  have hL := effective_native_cut_chord_log_power_vanishes B (L+6) hB
  have hNinv := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hLimit :
      Tendsto (fun N : ℕ=>5*(N:ℝ)^(-(1:ℝ)) +
        ((2*A^3)/ε)*((Real.log (N:ℝ))^(L+6)*(lowerCommonD N)^B*lowerCommonP N)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun _ : ℕ=>(5:ℝ)) atTop (𝓝 5) := tendsto_const_nhds
    have hA' : Tendsto (fun _ : ℕ=>(2*A^3)/ε) atTop (𝓝 ((2*A^3)/ε)) := tendsto_const_nhds
    have h := (h5.mul hNinv).add (hA'.mul hL)
    simpa only [mul_zero,add_zero,Function.comp_apply] using h
  filter_upwards [hLimit (Iic_mem_nhds hδ),effective_growing_chord_roster_sum_mean hA ha,
    effective_t4_actual_guard_loss ha hΓ 1 (by norm_num),eventually_ge_atTop (12:ℕ)]
    with N hSmall hMean hBad hN
  intro R hR h C w hW pay
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := zero_lt_one.trans_le hN1
  obtain ⟨hp,_,hh,_⟩ := integer_cut_polynomial_corridor
    (show 0≤sharedCutEta by norm_num [sharedCutEta]) (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN
  have hp0 : 0≤lowerCommonP N := (Real.rpow_nonneg hN0.le _).trans hp
  have hh0 : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hh
  have hLog := Real.log_nonneg hN1
  have hC : 0≤C := by unfold C; positivity
  have hPay (G : Graph) : 0≤pay G := by
    unfold pay
    apply Finset.sum_nonneg
    intro r _
    apply Finset.sum_nonneg
    intro x _
    unfold hostSeedIndicator
    split <;> positivity
  have hT : 0<ε*(N:ℝ)*h := by positivity
  have hMain := effective_actual_prefix_pay_tail N (t4ActualGood N a) pay hPay _ hT
  have hM := div_le_div_of_nonneg_right (hMean R hR C hC w hW) hT.le
  refine hMain.trans ((add_le_add hBad hM).trans ?_)
  have hR3 : ((R+3:ℕ):ℝ)≤A*(Real.log (N:ℝ))^2 := by
    push_cast at hR ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have hRR : (R:ℝ)≤A*(Real.log (N:ℝ))^2 := by
    have hq : (R:ℝ)≤((R+3:ℕ):ℝ) := by exact_mod_cast (show R≤R+3 by omega)
    exact hq.trans hR3
  have hGeom : 2*(R:ℝ)*((R+3:ℕ):ℝ)^2≤2*A^3*(Real.log (N:ℝ))^6 := by
    calc
      _ ≤ 2*(A*(Real.log (N:ℝ))^2)*(A*(Real.log (N:ℝ))^2)^2 := by gcongr
      _ = _ := by ring
  have hU :
      2*(R:ℝ)*((R+3:ℕ):ℝ)^2*(N:ℝ)*h*lowerCommonP N*C/(ε*(N:ℝ)*h) ≤
        ((2*A^3)/ε)*((Real.log (N:ℝ))^(L+6)*(lowerCommonD N)^B*lowerCommonP N) := by
    calc
      _ = (2*(R:ℝ)*((R+3:ℕ):ℝ)^2)*(lowerCommonP N*C/ε) := by
        field_simp [hε.ne',hN0.ne',hh0.ne']
      _ ≤ (2*A^3*(Real.log (N:ℝ))^6)*(lowerCommonP N*C/ε) :=
        mul_le_mul_of_nonneg_right hGeom (by positivity)
      _ = _ := by unfold C h; rw [pow_add]; ring
  exact (add_le_add_right hU _).trans hSmall

#print axioms effective_native_chord_roster_negligible
end
end JSP960.TrueFourCycle

