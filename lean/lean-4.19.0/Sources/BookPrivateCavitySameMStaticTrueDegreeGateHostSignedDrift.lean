module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDrift
public import BookPrivateCavitySameMStaticTrueDegreeGateHostDivideL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set intervalIntegral JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

def degreeGatePhysicalRawDrift (N : ℕ) (G : Graph) (base : Offer) (e : Edge) : ℝ :=
  let A := physicalCompleteOffers N
  let F := degreeGatePhysicalRootPay clockMeasure e.1 e.2 base A
  ∑ t∈liveProposals A G,(F (removeOffer G t)-F G)

theorem degree_gate_physical_signed_curvature_raw_bound (N : ℕ) (G : Graph) (base : Offer)
    (e : Edge) (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)) (hG : G.Nodup)
    (P : ℝ) (_hP : 0≤P)
    (hCurv : ∀ a∈Set.Icc (0:ℝ) 1,
      |∑ t∈liveProposals (physicalCompleteOffers N) G,degreeGateNativeRootCurvLimit N G e t base a|≤P) :
    |degreeGatePhysicalRawDrift N G base e|≤P/2 := by
  let T := liveProposals (physicalCompleteOffers N) G
  let K := fun (t : Offer) a=>degreeGateNativeRootCurvLimit N G e t base a
  have hK (t : Offer) : ContinuousOn (K t) (Set.Icc (0:ℝ) 1) :=
    degree_gate_native_root_curv_continuousOn N G e t base
      (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
  have hWeight : ContinuousOn (fun a : ℝ=>1-a) (Set.Icc (0:ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hI (t : Offer) : IntervalIntegrable (fun a=>(1-a)*K t a) volume 0 1 :=
    (hWeight.mul (hK t)).intervalIntegrable_of_Icc zero_le_one
  have hRaw := degree_gate_exact_physical_drift N G base e he hG
  change degreeGatePhysicalRawDrift N G base e=∑ t∈T,∫ a in (0:ℝ)..1,(1-a)*K t a at hRaw
  rw [hRaw,←intervalIntegral.integral_finsetSum (fun t _=>hI t)]
  simp only [←mul_sum]
  let f := fun a=>(1-a)*(∑ t∈T,K t a)
  change |∫ a in (0:ℝ)..1,f a|≤P/2
  have hF : ContinuousOn f (Set.Icc (0:ℝ) 1) :=
    hWeight.mul (continuousOn_finsetSum _ (fun t _=>hK t))
  have hB : IntervalIntegrable (fun a : ℝ =>(1-a)*P) volume 0 1 :=
    (hWeight.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hUpper := intervalIntegral.integral_mono_on zero_le_one (hF.abs.intervalIntegrable_of_Icc zero_le_one)
    hB (fun a ha=>by
      have ha' : a∈Set.Icc (0:ℝ) 1 := ha
      dsimp [f]
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha'.2)]
      exact mul_le_mul_of_nonneg_left (hCurv a ha') (sub_nonneg.mpr ha'.2))
  have hPoly : (∫ a in (0:ℝ)..1,(1-a)*P)=P/2 := by
    have hDiff (a : ℝ) : HasDerivAt (fun t=>P*(t-t^2/2)) ((1-a)*P) a := by
      convert (((hasDerivAt_id a).sub (((hasDerivAt_id a).pow 2).div_const 2)).const_mul P) using 1
      · rfl
      · norm_num
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (by fun_prop) (fun a _=>hDiff a) hB]
    ring
  exact hUpper.trans_eq hPoly

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
