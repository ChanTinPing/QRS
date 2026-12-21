module

public import TrueFourCycleIndependentOffThickRestrictedGramGrid
public import TrueFourCycleSameMOrdinaryNegativeDrift
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRawEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- Pair the true generator with the restricted private signed gradient.
The per-resource bound is on signed raw drift (sum of real increments),
not the more expensive sum of their absolute values. -/
theorem off_thick_exact_generator_debit
    (N i : ℕ) (G : Graph) (base : Offer) (q₀ B U : ℝ)
    (hNo : G.Nodup) (hSub : ∀ e∈G,e∈physicalCompleteGraph N)
    (hGeo : ∀ e∈G,e.1<e.2 ∧ e.2<N) (hB : 0≤B)
    (hRaw : ∀ e∈G.toFinset,|degreeGatePhysicalRawDrift N G base e|≤B)
    (hGrad : (∑ e∈G.toFinset,|ordinaryPhysicalGradient N base q₀ G e|)≤U) :
    ordinaryNativeNegativeDebit N base q₀ i G≤
      B*U/((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let grad := ordinaryPhysicalGradient N base q₀ G
  have hOne : ordinaryLiveMean (physicalCompleteOffers N)
      (fun _ S t=>ordinaryPrivateLinearJump N base q₀ S t) i G =
      (∑ e∈G.toFinset,grad e*degreeGatePhysicalRawDrift N G base e)/(T.card:ℝ) := by
    have h := ordinary_private_linear_physical_curvature N base q₀ G hNo hSub hGeo
    change ordinaryLiveMean (physicalCompleteOffers N)
      (fun _ S t=>ordinaryPrivateLinearJump N base q₀ S t) i G = _
    rw [show ordinaryLiveMean (physicalCompleteOffers N)
      (fun _ S t=>ordinaryPrivateLinearJump N base q₀ S t) i G =
      ordinaryLiveMean (physicalCompleteOffers N)
        (fun _ S t=>ordinaryPrivateLinearJump N base q₀ S t) 0 G by rfl, h]
    congr 1
    apply sum_congr rfl
    intro e he
    have he' : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr (hSub e (List.mem_toFinset.mp he)),List.mem_toFinset.mp he⟩
    have hd := degree_gate_exact_physical_drift N G base e he' hNo
    change degreeGatePhysicalRawDrift N G base e = _ at hd
    rw [hd]
  unfold ordinaryNativeNegativeDebit
  rw [hOne]
  have hU : 0≤U := (Finset.sum_nonneg fun _ _=>abs_nonneg _).trans hGrad
  have hM : (0:ℝ)≤T.card := by positivity
  apply max_le (by positivity)
  rw [←neg_div]
  apply div_le_div_of_nonneg_right _ hM
  refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc
    _ ≤ ∑ e∈G.toFinset,B*|grad e| := by
      apply sum_le_sum
      intro e he
      rw [abs_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hRaw e he) (abs_nonneg _)
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hGrad hB

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
