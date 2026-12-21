module

public import TrueFourCycleThinPositiveFreshAbsPrice
public import TrueFourCycleIndependentOffNativeTrueLongRootForkPriceScale
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- Normalize the absolute within-host value using
the exact number of occupied roots and the live offer mass. The six
common ports produce 6h/(Np)=6p at the same accepted rank. -/
theorem off_thin_actual_ordinary_host_harmonic_normalize
    (N i : ℕ) (hN : 12≤N) (hi : i≤lowerCommonSteps N) (G : Graph)
    (value : ℝ)
    (C B b g W : ℝ) (hC : 0≤C) (hB : 0≤B) (hW : 0≤W) :
    let h := sharedBFLD N i
    let p := sharedBFLp N i
    let m := (G.toFinset.card:ℝ)
    let T := liveProposals (physicalCompleteOffers N) G
    0< m → m*h/6≤(T.card:ℝ) →
    |value|≤
      m*(C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b))*degreeGateModelQ h 1*
        (6*h/((N:ℝ)*p))*W/(2*T.card) →
    W≤B*(N:ℝ)^g*Real.sqrt h →
    |value|≤
      offLongRootNativeHarmonic (18*C*B) (b-g) N i := by
  intro h p m T hm hLive hPrice hClock
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0<p := longInjective_density_pos hN hi
  have hh : 0<h := by unfold h sharedBFLD; exact mul_pos hN0 (pow_pos hp _)
  have hQ : 0≤degreeGateModelQ h 1 := by unfold degreeGateModelQ; positivity
  have hQ' := degree_gate_model_q_le_inverse_sqrt hh
  have hSqrt : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have hEq : Real.sqrt h=Real.sqrt (N:ℝ)*p := by
    change Real.sqrt ((N:ℝ)*p^2)=_
    rw [Real.sqrt_mul hN0.le,Real.sqrt_sq hp.le]
  have hPort : 6*h/((N:ℝ)*p)=6*p := by
    change 6*((N:ℝ)*p^2)/((N:ℝ)*p)=6*p
    field_simp [hN0.ne',hp.ne']; ring
  rw [hPort] at hPrice
  have hMass : 0< m*h/6 := by positivity
  have hT : 0<(T.card:ℝ) := hMass.trans_le hLive
  calc
    _ ≤ (m*(C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b))*(Real.sqrt h)⁻¹*
          (6*p)*(B*(N:ℝ)^g*Real.sqrt h))/(2*(m*h/6)) := by
      refine hPrice.trans ?_
      refine (div_le_div_of_nonneg_right ?_ (by positivity : 0≤2*(T.card:ℝ))).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hLive (by norm_num)))
      gcongr
    _ = (18*C*B)*(N:ℝ)^(-(b-g))/Real.sqrt h := by
      have hPow : (N:ℝ)^(-b)*(N:ℝ)^g=(N:ℝ)^(-(b-g)) := by
        rw [←Real.rpow_add hN0]
        congr 1
        ring
      calc
        _ = (18*C*B)*((N:ℝ)^(-b)*(N:ℝ)^g)*(Real.sqrt (N:ℝ)*p)/h := by
          field_simp [hm.ne',hh.ne',hSqrt.ne']; ring
        _ = _ := by
          rw [hPow,←hEq]
          apply (div_eq_div_iff hh.ne' hSqrt.ne').mpr
          rw [mul_assoc,←pow_two,Real.sq_sqrt hh.le]
    _ ≤ _ := by
      have hH : h=wheelCutDensity N (lowerCommonM₀ N) i := by
        change sharedBFLD N i=_
        rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
        rfl
      rw [hH]
      exact off_long_root_grid_price_scale N i hN hi (18*C*B) (b-g) (by positivity)

/-- Normalize the absolute within-host positive fresh sector using
the exact number of occupied roots and the live offer mass. The six
common ports produce 6h/(Np)=6p at the same accepted rank. -/
theorem off_thin_positive_fresh_host_normalize
    (N i : ℕ) (hN : 12≤N) (hi : i≤lowerCommonSteps N) (G : Graph)
    (base : Offer) (J d L : ℕ)
    (C B b g W : ℝ) (hC : 0≤C) (hB : 0≤B) (hW : 0≤W) :
    let h := sharedBFLD N i
    let p := sharedBFLp N i
    let m := (G.toFinset.card:ℝ)
    let T := liveProposals (physicalCompleteOffers N) G
    0< m → m*h/6≤(T.card:ℝ) →
    |offThinPositiveFreshNativeScore N d J L G base|≤
      m*(C*Real.sqrt (N:ℝ)*(N:ℝ)^(-b))*degreeGateModelQ h 1*
        (6*h/((N:ℝ)*p))*W/(2*T.card) →
    W≤B*(N:ℝ)^g*Real.sqrt h →
    |offThinPositiveFreshNativeScore N d J L G base|≤
      offLongRootNativeHarmonic (18*C*B) (b-g) N i :=
  off_thin_actual_ordinary_host_harmonic_normalize N i hN hi G
    (offThinPositiveFreshNativeScore N d J L G base) C B b g W hC hB hW

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
