module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkFiniteHostPrice
public import TrueFourCycleIndependentOffNativeTrueLongRootForkNominalCleanCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- The whole actual dial payment: compare the true live offer mass
to the same physical direction count; no N² roof in place of m. -/
theorem off_long_root_whole_price_normalize
    (N i J L depth : ℕ) (hN : 12≤N) (hi : i≤lowerCommonSteps N)
    (hStage : actualCut (3/20 : ℝ) N≤ i)
    (base : Offer) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (dial C b g B : ℝ) (hC : 0≤C) (hB : 0≤B)
    (Jf Df : ℕ→ℕ→ℕ) (hJ : Jf N i=J) (hDepth : Df N i=depth) :
    let h := sharedBFLD N i
    let p := sharedBFLp N i
    let m := (G.toFinset.card:ℝ)
    let R := offLongRootLiveDirections N G
    let A := fun u : ℕ×ℕ=>offNativeTrueLongRootForkRoster N depth L u.1 u.2 G base
    let grad := offShortReleaseActualGradient N base G
    0< m →
    m*h/6≤(liveProposals (physicalCompleteOffers N) G).card →
    |∑ u∈offNativeRootForkLongLengths J L,∑ z∈A u,
       grad z.1*degreeGateNativeMarkedCoefficient N depth G 1 dial z| ≤
      (R.card:ℝ)*(C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b))*(degreeGateModelQ h 1)*p*
        (B*(N:ℝ)^g*Real.sqrt h) →
    |offLongRootActualScore L base Jf Df N i G dial|≤
      offLongRootNativeHarmonic (24*C*B) (b-g) N i := by
  intro h p m R A grad hm hLive hPrice
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0<p := longInjective_density_pos hN hi
  have hh : 0<h := by unfold h sharedBFLD; exact mul_pos hN0 (pow_pos hp _)
  have hQ : 0≤degreeGateModelQ h 1 := by unfold degreeGateModelQ; positivity
  have hQ' := degree_gate_model_q_le_inverse_sqrt hh
  have hR : (R.card:ℝ)≤2*m := by
    dsimp only [R,m]
    exact_mod_cast off_long_root_live_directions_card N G hG
  have hM : 0<((liveProposals (physicalCompleteOffers N) G).card:ℝ) :=
    (show 0< m*h/6 by positivity).trans_le hLive
  have hSqrt : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have hEq : Real.sqrt h=Real.sqrt (N:ℝ)*p := by
    change Real.sqrt ((N:ℝ)*p^2)=_
    rw [Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le]
  rw [offLongRootActualScore,ite_eq_left hStage,hJ,hDepth]
  simp only [offNativeRetainedDialScore]
  rw [←Finset.sum_div,←Finset.mul_sum,abs_div,abs_of_pos hM,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hL : 0< m*h/6 := by positivity
  calc
    _ ≤ 2*((2*m)*(C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b))*(Real.sqrt h)⁻¹*p*
          (B*(N:ℝ)^g*Real.sqrt h))/(m*h/6) := by
      refine (div_le_div_of_nonneg_right ?_ hM.le).trans
        (div_le_div_of_nonneg_left (by positivity) hL hLive)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine hPrice.trans ?_
      gcongr
    _ = (24*C*B)*(N:ℝ)^(-(b-g))/Real.sqrt h := by
      have hPow : (N:ℝ)^(-b)*(N:ℝ)^g=(N:ℝ)^(-(b-g)) := by
        rw [←Real.rpow_add hN0]; congr 1; ring
      have he : 2*((2*m)*(C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b))*(Real.sqrt h)⁻¹*p*
          (B*(N:ℝ)^g*Real.sqrt h))/(m*h/6) =
          (24*C*B)*((N:ℝ)^(-b)*(N:ℝ)^g)*(Real.sqrt (N:ℝ)*p)/h := by
        field_simp [hm.ne',hh.ne',hSqrt.ne']
        ring
      rw [he,hPow,←hEq]
      have hRootDiv : Real.sqrt h/h=1/Real.sqrt h := by
        apply (div_eq_div_iff hh.ne' hSqrt.ne').2
        rw [←pow_two, Real.sq_sqrt hh.le, one_mul]
      rw [mul_div_assoc, hRootDiv, mul_one_div]
    _ ≤ _ := by
      have hH : h=wheelCutDensity N (lowerCommonM₀ N) i := by
        change sharedBFLD N i=_
        rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
        rfl
      rw [hH]
      exact off_long_root_grid_price_scale N i hN hi (24*C*B) (b-g) (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
