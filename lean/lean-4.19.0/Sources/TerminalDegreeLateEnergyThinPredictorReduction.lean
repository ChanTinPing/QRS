module

public import TerminalDegreeLateEnergyThinPredictorTail
public import TerminalDegreeLateEnergyThinPredictorAnnealed
public import TerminalDegreeLateEnergyThinPredictorNoise
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Real Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Topology Classical BigOperators
noncomputable section

def degreeGateThinPointwiseRawRate (ν : ℝ) (r : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop,∀ i<JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N,
    ∀ G,degreeGateThinStrongPrefix N r i G →
    ∀ base : Offer,∀ e∈G.toFinset,
      |degreeGatePhysicalRawDrift N G base e|≤
      (N:ℝ)^ν*(√(sharedBFLD N i))⁻¹*
        (if i<nativeDegreeGridEarly N then 1 else thinDegreeMovingStripe N i)

set_option maxHeartbeats 2200000 in
theorem degree_gate_thin_finish_predictor_from_raw {v : ℝ}
    (hv : 0<v) (hvγ : v≤lateDegreeThinGamma/1000000)
    (hRaw : ∀ r : ℕ,degreeGateThinPointwiseRawRate (1000*v) r) (base : Offer) :
    Tendsto (lateDegreeThinPredTail base) atTop (𝓝 0) := by
  let ν := 1000*v
  let c := lateDegreeThinA/12
  have hc : 0<c := by norm_num [c,lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM]
  have hν : 0<ν := by dsimp [ν]; positivity
  have hca : 6*c≤lateDegreeThinA := by norm_num [c,lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM]
  have hcm : 6*c≤1/2 := by norm_num [c,lateDegreeThinA,lateDegreeThinGamma,lateDegreeThinM]
  have hNoise := degree_gate_thin_actual_prefix_noise_rate_from_stripe hv
    (show v≤lateDegreeThinGamma/10000 by exact hvγ.trans (by norm_num [lateDegreeThinGamma,lateDegreeThinM]))
  have hMean := degree_gate_thin_actual_annealed_raw_rate hc hca hcm hν
  have hν16 : 16*v≤ν := by dsimp [ν]; linarith
  have hGridExp : 2*ν≤(1:ℝ)/100000000000000000 := by
    dsimp [ν]
    norm_num [lateDegreeThinGamma,lateDegreeThinM] at hvγ
    linarith
  apply degree_gate_thin_predictor_from_energy_budget base 100 (2*ν) (by norm_num) hGridExp
  intro r
  filter_upwards [hNoise,hMean,hRaw r,degree_gate_thin_actual_schedule_physical,
    eventually_ge_atTop (12:ℕ)] with N hNoise hMean hRaw hSchedule hN
  let C := (N:ℝ)^ν
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hC : 1≤C := Real.one_le_rpow hN1 hν.le
  have hBudget := hSchedule r base C hC
    (fun i hi g hg t ht=>(hNoise r i g hg base t ht).trans (by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hν16) (by positivity)))
    (fun i hi g hg e he=>by
      have H := hRaw i hi g hg base e he
      have hζ : thinDegreeMovingStripe N i=thinDegreeGridStripe N/(√(N:ℝ)*sharedBFLp N i) := by
        unfold thinDegreeMovingStripe thinDegreeGridStripe
        rw [degree_gate_moving_stripe_factor N lateDegreeThinM i lateDegreeThinGamma (by omega)
          (thin_degree_grid_p_pos hN hi.le)]
        unfold sharedBFLD
        rw [sqrt_mul hN0.le,sqrt_sq (thin_degree_grid_p_pos hN hi.le).le,mul_div_assoc]
      simpa only [hζ] using H)
    (fun i hi _=>hMean r i hi.le base)
  have hC' : 100*C^2=100*(N:ℝ)^(2*ν) := by
    unfold C
    rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]
    congr 2; norm_num; ring
  rwa [hC'] at hBudget

#print axioms degree_gate_thin_finish_predictor_from_raw
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
