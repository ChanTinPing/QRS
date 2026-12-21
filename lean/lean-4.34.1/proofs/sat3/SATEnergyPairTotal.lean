module

public import SATEnergyNativeTaxes
@[expose] public section

/-! Edge entropy is finite, so the signed-price averages over finite
heads converge without an a priori bound on the incoming densities. -/
noncomputable section
open scoped Classical ENNReal Topology
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport.Pair
open EnergyBridge
variable {d : ℕ}
set_option maxHeartbeats 270000

abbrev Letter (d : ℕ) := SignedLiteralEdgeReport d
abbrev Two (d : ℕ) := Fin 2 → CompactPosterior (Letter d)
def incoming (Γ : SignedReports d) := fun k : Fin 2 => Γ (!finTwoEquiv k)
def law (Γ : SignedReports d) : Measure (Two d) := (ProbabilityMeasure.pi (incoming Γ) : Measure _)
instance (Γ : SignedReports d) : IsProbabilityMeasure (law Γ) := (ProbabilityMeasure.pi (incoming Γ)).property

def z (j : Letter d) (q : Two d) := portPrior j * readings portPrior (fun _ => j) q
def levy (j : Letter d) := taxOf portPrior (fun _ : Fin 2 => j)
def edgeHead (Γ : SignedReports d) (s : Finset (Letter d)) :=
  ∫ q,cash (∑ j ∈ s,z j q) ∂law Γ

theorem prior_sum (d : ℕ) : HasSum (fun j : Letter d => portPrior j) 1 := by
  let _ := portProb d
  have h : (∑' j,signedActualEdgeLaw d {j}) = 1 := by
    simpa using (lintegral_countable' (μ:=signedActualEdgeLaw d) (fun _ => 1)).symm
  have ht := (ENNReal.summable_toReal (h.trans_ne ENNReal.one_ne_top)).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun j => measure_ne_top (signedActualEdgeLaw d) {j}),h,
    ENNReal.toReal_one] at ht
  exact ht

theorem tax_sum (d : ℕ) : Summable fun j : Letter d => portPrior j * levy j := by
  have h := ENNReal.summable_toReal (signedActualEdgeEntropy_finite d)
  have ha (j : Letter d) : 0 ≤ -Real.log (portPrior j) :=
    neg_nonneg.mpr (Real.log_nonpos (prior_bounds j).1 (prior_bounds j).2)
  unfold countableEntropy countableInformation at h
  have he : Summable (fun j : Letter d => portPrior j * -Real.log (portPrior j)) := by
    have hx (j : Letter d) : (ENNReal.ofReal (-Real.log (signedActualEdgeLaw d {j}).toReal)).toReal =
        -Real.log (portPrior j) := ENNReal.toReal_ofReal (ha j)
    simpa only [ENNReal.toReal_mul,hx,portPrior,Measure.real] using h
  simpa only [levy,taxOf,Fin.sum_univ_two,mul_add] using he.add he

variable {Γ : SignedReports d}
theorem edge_limit (hb : ∀ b j,posteriorBarycentre (Γ b : Measure _) j = signedActualEdgeLaw d {j}) :
    Tendsto (edgeHead Γ) atTop (𝓝 (∫ q,cash (∑' j,z j q) ∂law Γ)) := by
  have hp (j : Letter d) := (prior_bounds j).1
  refine (density_cash_limit (law Γ) portPrior levy z hp
    (fun j => by unfold levy taxOf; exact sum_nonneg fun _ _ => neg_nonneg.mpr (Real.log_nonpos (hp j) (prior_bounds j).2))
    (fun j q => mul_nonneg (hp j) (readings_nonneg _ _ hp q)) ?_ ?_
    (fun j => readings_cap _ _ _ (hp j) hp (fun h _ => lt_of_le_of_ne (hp j) (Ne.symm h)))
    (fun j h q => by rw [z,h,zero_mul]) (prior_sum d).summable (tax_sum d)).2
  · exact fun j => (continuous_const.mul (readings_cont portPrior (fun _ : Fin 2 => j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro j
    by_cases h : portPrior j = 0
    · simp [z,h]
    have he := readings_integral (incoming Γ) portPrior (fun _ => j)
      (fun _ => lt_of_le_of_ne (hp j) (Ne.symm h)) (fun k x => congrArg ENNReal.toReal (hb _ x))
    rw [show z j = fun q => portPrior j * readings portPrior (fun _ => j) q from rfl,
      integral_const_mul,law,he,mul_one]

#print axioms edge_limit
end Response.SATModel.ReverseReport.Pair
